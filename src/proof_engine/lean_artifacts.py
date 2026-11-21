from __future__ import annotations

import os
import re
import shutil
import uuid
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from .errors import ValidationError
from .io import (
    canonical_bytes,
    load_json_stable,
    project_relative,
    resolve_inside,
    sha256_bytes,
    sha256_file,
)


@dataclass(frozen=True)
class LeanArtifactBuildPlan:
    project_root: Path
    lean_root: Path
    entry_module: str
    entry_source: Path
    canonical_olean: Path
    canonical_ilean: Path
    olean_candidates: tuple[Path, ...]
    ilean_candidates: tuple[Path, ...]
    before: dict[str, tuple[int, int, str] | None]
    command: tuple[str, ...]
    allowed_lake_build_roots: tuple[Path, ...]


def _inside(path: Path, root: Path) -> bool:
    try:
        path.resolve().relative_to(root.resolve())
    except ValueError:
        return False
    return True


def _allowed_artifact_path(path: Path, roots: tuple[Path, ...]) -> bool:
    return any(_inside(path, root) for root in roots)


def _artifact_path_label(project_root: Path, path: Path) -> str:
    resolved = path.resolve()
    if _inside(resolved, project_root):
        return project_relative(project_root, resolved).replace("\\", "/")
    return "external:" + resolved.as_posix()


def _lake_build_dir(
    lean_root: Path,
    *,
    allowed_lake_build_roots: tuple[Path, ...] = (),
) -> Path | None:
    """Return Lake's configured build directory without starting Lake/Lean."""

    toml = lean_root / "lakefile.toml"
    lake_lean = lean_root / "lakefile.lean"
    if toml.is_file():
        text = toml.read_text(encoding="utf-8", errors="replace")
        match = re.search(r'(?m)^\s*buildDir\s*=\s*"([^"\r\n]+)"\s*$', text)
    elif lake_lean.is_file():
        text = lake_lean.read_text(encoding="utf-8", errors="replace")
        match = re.search(r'(?m)\bbuildDir\s*:=\s*"([^"\r\n]+)"', text)
    else:
        return None
    relative = match.group(1) if match is not None else ".lake/build"
    build_dir = (lean_root / relative).resolve()
    if not _inside(build_dir, lean_root) and not _allowed_artifact_path(
        build_dir, allowed_lake_build_roots
    ):
        raise ValidationError(
            "Lake buildDir escapes the managed Lean root and every explicitly "
            "allowed external Lake build root"
        )
    return build_dir


def lean_module_artifact_paths(
    lean_root: Path,
    entry_module: str,
    *,
    allowed_lake_build_roots: tuple[Path, ...] = (),
) -> tuple[Path, Path] | None:
    build_dir = _lake_build_dir(
        lean_root, allowed_lake_build_roots=allowed_lake_build_roots
    )
    if build_dir is None:
        return None
    module_path = Path(*entry_module.split("."))
    artifact_base = build_dir / "lib" / "lean" / module_path
    return artifact_base.with_suffix(".olean"), artifact_base.with_suffix(".ilean")


def _fingerprint(path: Path) -> tuple[int, int, str] | None:
    if not path.is_file():
        return None
    stat = path.stat()
    return stat.st_mtime_ns, stat.st_size, sha256_file(path)


def _explicit_output(
    command: list[str],
    flag: str,
    cwd: Path,
    project_root: Path,
    allowed_lake_build_roots: tuple[Path, ...],
) -> Path | None:
    try:
        index = command.index(flag)
    except ValueError:
        return None
    if index + 1 >= len(command):
        raise ValidationError(f"Lean command {flag} flag has no output path")
    candidate = Path(command[index + 1])
    if not candidate.is_absolute():
        candidate = cwd / candidate
    candidate = candidate.resolve()
    if not _inside(candidate, project_root) and not _allowed_artifact_path(
        candidate, allowed_lake_build_roots
    ):
        raise ValidationError(f"Lean command {flag} output escapes the project")
    return candidate


def prepare_importable_lean_artifact(
    *,
    project_root: Path,
    lean_root: Path,
    entry_module: str,
    command: list[str],
    cwd: Path,
    allowed_lake_build_roots: tuple[Path, ...] = (),
) -> LeanArtifactBuildPlan | None:
    """Prepare one compiler run to leave an importable canonical artifact.

    A direct ``lean`` invocation is amended with ``-o``/``-i`` when it did not
    already select an output.  Wrapper scripts may keep their own output path;
    after success their freshly written module-local artifact is copied into
    Lake's canonical ``buildDir/lib/lean`` tree.
    """

    paths = lean_module_artifact_paths(
        lean_root,
        entry_module,
        allowed_lake_build_roots=allowed_lake_build_roots,
    )
    if paths is None:
        return None
    canonical_olean, canonical_ilean = paths
    entry_source = lean_root.joinpath(*entry_module.split(".")).with_suffix(".lean")
    if not entry_source.is_file():
        raise ValidationError(
            f"Lean entry module source is missing: {entry_source}"
        )

    executable = list(command)
    lean_index = next(
        (
            index
            for index, token in enumerate(executable)
            if Path(token).name.lower() in {"lean", "lean.exe"}
        ),
        None,
    )
    if lean_index is not None and "-o" not in executable:
        executable[lean_index + 1 : lean_index + 1] = [
            "-o",
            str(canonical_olean),
            "-i",
            str(canonical_ilean),
        ]

    local_base = entry_source.with_suffix("")
    local_olean = local_base.with_suffix(".olean")
    local_ilean = local_base.with_suffix(".ilean")
    explicit_olean = _explicit_output(
        executable, "-o", cwd, project_root, allowed_lake_build_roots
    )
    explicit_ilean = _explicit_output(
        executable, "-i", cwd, project_root, allowed_lake_build_roots
    )
    olean_candidates = tuple(
        dict.fromkeys(
            path
            for path in (canonical_olean, local_olean, explicit_olean)
            if path is not None
        )
    )
    ilean_candidates = tuple(
        dict.fromkeys(
            path
            for path in (canonical_ilean, local_ilean, explicit_ilean)
            if path is not None
        )
    )
    candidates = (*olean_candidates, *ilean_candidates)
    before = {str(path): _fingerprint(path) for path in candidates}
    canonical_olean.parent.mkdir(parents=True, exist_ok=True)
    return LeanArtifactBuildPlan(
        project_root=project_root,
        lean_root=lean_root,
        entry_module=entry_module,
        entry_source=entry_source,
        canonical_olean=canonical_olean,
        canonical_ilean=canonical_ilean,
        olean_candidates=olean_candidates,
        ilean_candidates=ilean_candidates,
        before=before,
        command=tuple(executable),
        allowed_lake_build_roots=allowed_lake_build_roots,
    )


def _fresh_candidate(
    candidates: tuple[Path, ...], before: dict[str, tuple[int, int, str] | None]
) -> Path | None:
    for candidate in candidates:
        after = _fingerprint(candidate)
        if after is not None and after != before.get(str(candidate)):
            return candidate
    return None


def _atomic_copy(source: Path, destination: Path) -> None:
    destination.parent.mkdir(parents=True, exist_ok=True)
    temporary = destination.with_name(
        f".{destination.name}.{os.getpid()}.{uuid.uuid4().hex}.tmp"
    )
    try:
        shutil.copy2(source, temporary)
        os.replace(temporary, destination)
    finally:
        temporary.unlink(missing_ok=True)


def finalize_importable_lean_artifact(
    plan: LeanArtifactBuildPlan,
) -> dict[str, Any]:
    produced_olean = _fresh_candidate(plan.olean_candidates, plan.before)
    if produced_olean is None:
        raise ValidationError(
            "successful Lean command did not create or refresh an importable .olean; "
            "compile the gate module with -o or make its build script emit Entry.olean"
        )
    if produced_olean != plan.canonical_olean:
        _atomic_copy(produced_olean, plan.canonical_olean)

    produced_ilean = _fresh_candidate(plan.ilean_candidates, plan.before)
    if produced_ilean is not None and produced_ilean != plan.canonical_ilean:
        _atomic_copy(produced_ilean, plan.canonical_ilean)

    source_local_olean = plan.entry_source.with_suffix(".olean")
    source_local_ilean = plan.entry_source.with_suffix(".ilean")
    if produced_olean == source_local_olean:
        source_local_olean.unlink(missing_ok=True)
    if produced_ilean == source_local_ilean:
        source_local_ilean.unlink(missing_ok=True)

    payload: dict[str, Any] = {
        "schema_version": 1,
        "module": plan.entry_module,
        "entry_source_path": project_relative(
            plan.project_root, plan.entry_source
        ).replace("\\", "/"),
        "entry_source_sha256": sha256_file(plan.entry_source),
        "olean_path": _artifact_path_label(
            plan.project_root, plan.canonical_olean
        ),
        "olean_sha256": sha256_file(plan.canonical_olean),
    }
    if plan.canonical_ilean.is_file():
        payload.update(
            {
                "ilean_path": _artifact_path_label(
                    plan.project_root, plan.canonical_ilean
                ),
                "ilean_sha256": sha256_file(plan.canonical_ilean),
            }
        )
    return payload


def validate_importable_lean_artifact(
    *,
    project_root: Path,
    lean_root: Path,
    entry_module: str,
    receipt_payload: dict[str, Any],
    allowed_lake_build_roots: tuple[Path, ...] = (),
) -> None:
    artifact = receipt_payload.get("importable_artifact")
    if not isinstance(artifact, dict) or artifact.get("schema_version") != 1:
        raise ValidationError("kernel receipt lacks importable Lean artifact evidence")
    if artifact.get("module") != entry_module:
        raise ValidationError("kernel receipt artifact module drifted")

    # A directly consumed theorem from a dependency package is already built
    # in that package's canonical Lake artifact tree.  Its receipt pins the
    # exact source and olean paths instead of pretending that the module lives
    # under this project's own build tree.
    if artifact.get("external_dependency") is True:
        source_relative = artifact.get("entry_source_path")
        olean_relative = artifact.get("olean_path")
        if not isinstance(source_relative, str) or not isinstance(olean_relative, str):
            raise ValidationError("external dependency artifact paths are malformed")
        entry_source = resolve_inside(project_root, source_relative)
        canonical_olean = resolve_inside(project_root, olean_relative)
        if not entry_source.is_file() or sha256_file(entry_source) != artifact.get(
            "entry_source_sha256"
        ):
            raise ValidationError("external dependency source hash drifted")
        if not canonical_olean.is_file() or sha256_file(canonical_olean) != artifact.get(
            "olean_sha256"
        ):
            raise ValidationError("external dependency canonical olean is missing or stale")
        if "ilean_path" in artifact or "ilean_sha256" in artifact:
            raise ValidationError("external dependency receipt must not invent a local ilean")
        return

    expected = lean_module_artifact_paths(
        lean_root,
        entry_module,
        allowed_lake_build_roots=allowed_lake_build_roots,
    )
    if expected is None:
        return
    canonical_olean, canonical_ilean = expected

    entry_source = lean_root.joinpath(*entry_module.split(".")).with_suffix(".lean")
    expected_source = project_relative(project_root, entry_source).replace("\\", "/")
    expected_olean = _artifact_path_label(project_root, canonical_olean)
    if artifact.get("entry_source_path") != expected_source:
        raise ValidationError("kernel receipt artifact source path drifted")
    if artifact.get("olean_path") != expected_olean:
        raise ValidationError("kernel receipt artifact is outside Lake's canonical module tree")
    if not entry_source.is_file() or sha256_file(entry_source) != artifact.get(
        "entry_source_sha256"
    ):
        raise ValidationError("kernel receipt artifact source hash drifted")
    if not canonical_olean.is_file() or sha256_file(canonical_olean) != artifact.get(
        "olean_sha256"
    ):
        raise ValidationError("kernel receipt importable .olean is missing or stale")

    if "ilean_path" in artifact or "ilean_sha256" in artifact:
        expected_ilean = _artifact_path_label(project_root, canonical_ilean)
        if artifact.get("ilean_path") != expected_ilean:
            raise ValidationError("kernel receipt .ilean path drifted")
        if not canonical_ilean.is_file() or sha256_file(
            canonical_ilean
        ) != artifact.get("ilean_sha256"):
            raise ValidationError("kernel receipt .ilean is missing or stale")


def validate_kernel_receipt_contract(
    *,
    project_root: Path,
    lean_root: Path,
    checks_path: Path,
    entry_module: str,
    receipt_payload: dict[str, Any],
    allowed_lake_build_roots: tuple[Path, ...] = (),
) -> None:
    """Validate the live check inputs and canonical artifact pinned by a receipt."""

    check_contract = receipt_payload.get("formalization_check_contract")
    check_sha256 = receipt_payload.get("check_sha256")
    if not isinstance(check_contract, dict) or not isinstance(check_sha256, str):
        raise ValidationError("kernel receipt predates a hash-bound check contract")
    if sha256_bytes(canonical_bytes(check_contract)) != check_sha256:
        raise ValidationError("kernel receipt formalization check contract drifted")
    check_id = check_contract.get("id")
    live_payload = load_json_stable(checks_path)
    live_rows = live_payload.get("checks") if isinstance(live_payload, dict) else None
    if not isinstance(live_rows, list):
        raise ValidationError("formalization check registry is malformed")
    live_check = next(
        (
            row
            for row in live_rows
            if isinstance(row, dict) and row.get("id") == check_id
        ),
        None,
    )
    if not isinstance(live_check, dict):
        raise ValidationError("kernel receipt formalization check is no longer registered")
    if sha256_bytes(canonical_bytes(live_check)) != check_sha256:
        raise ValidationError("kernel receipt formalization check definition drifted")

    recorded_inputs = receipt_payload.get("input_sha256s")
    if not isinstance(recorded_inputs, dict):
        raise ValidationError("kernel receipt lacks formalization input hashes")
    for row in live_check.get("inputs", []):
        if not isinstance(row, dict):
            raise ValidationError("formalization check input is malformed")
        relative = row.get("path")
        digest = row.get("sha256")
        if not isinstance(relative, str) or not isinstance(digest, str):
            raise ValidationError("formalization check input lacks path or hash")
        source = (project_root / relative).resolve()
        if not _inside(source, project_root) or not source.is_file():
            raise ValidationError(f"formalization check input is missing: {relative}")
        recorded = recorded_inputs.get(relative.replace("\\", "/"))
        if sha256_file(source) != digest or recorded != digest:
            raise ValidationError(f"kernel receipt formalization input drifted: {relative}")

    validate_importable_lean_artifact(
        project_root=project_root,
        lean_root=lean_root,
        entry_module=entry_module,
        receipt_payload=receipt_payload,
        allowed_lake_build_roots=allowed_lake_build_roots,
    )
