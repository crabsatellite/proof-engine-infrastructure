from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import FIRST_COMPLETED, Future, ThreadPoolExecutor, wait
from contextlib import contextmanager
from pathlib import Path
from typing import Any, Sequence

from .errors import ValidationError
from .io import (
    atomic_write_batch,
    canonical_bytes,
    load_json_stable,
    project_relative,
    registry_lock,
    sha256_bytes,
    sha256_file,
    utc_now,
)
from .process_tree import run_process_tree

LEAN_MODULE_TIMEOUT_SECONDS = 60.0
from .paths import ProjectPaths


def _available_subst_drive() -> str:
    for letter in "ZYXWVUTSRQPONMLKJIHGFED":
        drive = f"{letter}:"
        if not Path(f"{drive}\\").exists():
            return drive
    raise ValidationError("no collision-safe drive letter is available for Lean batch compilation")


def _existing_subst_mappings() -> dict[str, Path]:
    if os.name != "nt":
        return {}
    completed = subprocess.run(
        ["subst.exe"],
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
    )
    if completed.returncode != 0:
        return {}
    mappings: dict[str, Path] = {}
    for raw_line in (completed.stdout or "").splitlines():
        match = re.match(r"^([A-Za-z]:)\\:\s*=>\s*(.+?)\s*$", raw_line)
        if match:
            mappings[match.group(1).upper()] = Path(match.group(2))
    return mappings


def _subst_target_key(path: Path) -> str:
    return os.path.normcase(os.path.abspath(str(path)))


def _select_subst_drive(lean_root: Path) -> tuple[str, bool]:
    # A mapping left by another process can be visible to the launcher while
    # still behaving inconsistently in a newly created Job Object after a
    # reboot.  Give each batch its own mapping and remove only that mapping in
    # the existing finally block.
    return _available_subst_drive(), True


def _subst_allocation_lock_path() -> Path:
    base = os.environ.get("LOCALAPPDATA") or tempfile.gettempdir()
    return Path(base) / "ProofEngine" / "subst-allocation.lock"


def _acquire_subst_drive(lean_root: Path) -> tuple[str, bool]:
    """Atomically select and create one private Windows SUBST mapping.

    Drive discovery and ``subst.exe`` creation must be one cross-process
    transaction.  Otherwise two concurrent draft or batch builds can both
    observe (for example) ``Z:`` as free and the second fails with ``Drive
    already SUBSTed`` before Lean starts.
    """

    if os.name != "nt":
        return "", False
    with registry_lock(
        _subst_allocation_lock_path(),
        stale_after_seconds=300,
        wait_timeout_seconds=300.0,
    ):
        for _attempt in range(24):
            drive = _available_subst_drive()
            try:
                _run_subst([drive, str(lean_root)])
            except ValidationError as exc:
                if "already SUBSTed" not in str(exc):
                    raise
                time.sleep(0.05)
                continue
            return drive, True
    raise ValidationError("could not reserve a collision-safe SUBST drive")


def _module_path(module: str) -> Path:
    parts = module.strip().split(".")
    if not parts or any(not part or part in {".", ".."} for part in parts):
        raise ValidationError(f"invalid Lean module name: {module!r}")
    if any("/" in part or "\\" in part for part in parts):
        raise ValidationError(f"invalid Lean module name: {module!r}")
    return Path(*parts)


def _lean_output_path(path: Path, short_root: Path) -> str:
    if os.name == "nt":
        return f"\\\\?\\{path}"
    return str(path.relative_to(short_root))


def _run_subst(arguments: Sequence[str]) -> None:
    completed = subprocess.run(
        ["subst.exe", *arguments],
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
    )
    if completed.returncode != 0:
        diagnostic = (completed.stderr or completed.stdout).strip()
        raise ValidationError(f"subst failed: {diagnostic or completed.returncode}")


_IMPORT_LINE = re.compile(
    r"^\s*(?:(?:public|private)\s+)?import\s+(.+?)(?:\s+--.*)?$"
)


def _ordered_unique_modules(modules: Sequence[str]) -> list[str]:
    ordered: list[str] = []
    seen: set[str] = set()
    for module in modules:
        normalized = ".".join(_module_path(module).parts)
        if normalized not in seen:
            seen.add(normalized)
            ordered.append(normalized)
    return ordered


def _source_imports(source: Path) -> set[str]:
    """Return direct Lean imports without expanding the transitive library."""

    imports: set[str] = set()
    try:
        lines = source.read_text(encoding="utf-8-sig").splitlines()
    except OSError as exc:
        raise ValidationError(f"cannot read Lean source {source}: {exc}") from exc
    for line in lines:
        match = _IMPORT_LINE.match(line)
        if match is None:
            continue
        for token in match.group(1).split():
            if token in {"all", "prelude"} or token.startswith("--"):
                continue
            try:
                imports.add(".".join(_module_path(token).parts))
            except ValidationError:
                # Lean import modifiers evolve independently of this compiler
                # lane.  Unknown tokens remain Lean's responsibility; known
                # module names are still enough to order the local closure.
                continue
    return imports


def local_lean_module_closure(
    lean_root: Path, entry_modules: Sequence[str]
) -> list[str]:
    """Return the dependency-first closure of sources owned by ``lean_root``.

    Lake libraries in research projects are often split across many historical
    targets, while semantic Gate entries import the current root modules
    directly.  The compiler lane therefore follows the literal import graph
    instead of assuming that Lake's default target enumerates every source.
    Imports whose source is outside ``lean_root`` remain external artifacts.
    """

    lean_root = lean_root.resolve()
    ordered: list[str] = []
    visiting: set[str] = set()
    visited: set[str] = set()

    def visit(raw_module: str) -> None:
        module = ".".join(_module_path(raw_module).parts)
        if module in visited:
            return
        if module in visiting:
            raise ValidationError(
                f"cycle in local Lean source imports at module {module}"
            )
        source = lean_root / _module_path(module).with_suffix(".lean")
        if not source.is_file():
            return
        visiting.add(module)
        for imported in sorted(_source_imports(source)):
            imported_source = (
                lean_root / _module_path(imported).with_suffix(".lean")
            )
            if imported_source.is_file():
                visit(imported)
        visiting.remove(module)
        visited.add(module)
        ordered.append(module)

    for module in _ordered_unique_modules(entry_modules):
        visit(module)
    return ordered


def _configured_external_build_dir(source_root: Path) -> Path | None:
    toml = source_root / "lakefile.toml"
    lake_lean = source_root / "lakefile.lean"
    if toml.is_file():
        text = toml.read_text(encoding="utf-8", errors="replace")
        match = re.search(r'(?m)^\s*buildDir\s*=\s*"([^"\r\n]+)"\s*$', text)
    elif lake_lean.is_file():
        text = lake_lean.read_text(encoding="utf-8", errors="replace")
        match = re.search(r'(?m)\bbuildDir\s*:=\s*"([^"\r\n]+)"', text)
    else:
        return None
    raw = match.group(1) if match is not None else ".lake/build"
    build_dir = Path(raw)
    if not build_dir.is_absolute():
        build_dir = source_root / build_dir
    return build_dir.resolve()


def project_external_lean_artifact_roots(
    project_root: Path,
    lean_root: Path,
    local_modules: Sequence[str],
) -> list[Path]:
    """Locate canonical project artifacts for imports owned by sibling roots.

    Only the build directory declared beside the exact sibling source is
    accepted.  Aggregate caches containing another copy of the same module are
    deliberately ignored, avoiding an arbitrary first-match normalization.
    Package/toolchain imports are left to ``lake env``.
    """

    project_root = project_root.resolve()
    lean_root = lean_root.resolve()
    external_modules: set[str] = set()
    for module in _ordered_unique_modules(local_modules):
        source = lean_root / _module_path(module).with_suffix(".lean")
        if not source.is_file():
            continue
        for imported in _source_imports(source):
            if not (
                lean_root / _module_path(imported).with_suffix(".lean")
            ).is_file():
                external_modules.add(imported)

    roots: list[Path] = []
    seen: set[Path] = set()
    for module in sorted(external_modules):
        relative = _module_path(module).with_suffix(".lean")
        for candidate in project_root.rglob(relative.name):
            resolved_candidate = candidate.resolve()
            try:
                resolved_candidate.relative_to(project_root)
            except ValueError:
                # Do not adopt package/junction sources that resolve outside
                # the canonical project just because they are reachable via a
                # directory link below it.
                continue
            if any(part in {".lake", "packages"} for part in candidate.parts):
                continue
            try:
                resolved_candidate.relative_to(lean_root)
                continue
            except ValueError:
                pass
            if tuple(candidate.parts[-len(relative.parts) :]) != relative.parts:
                continue
            source_root = candidate.parent
            for _ in relative.parts[:-1]:
                source_root = source_root.parent
            build_dir = _configured_external_build_dir(source_root)
            if build_dir is None:
                continue
            artifact_root = build_dir / "lib" / "lean"
            artifact = artifact_root / _module_path(module).with_suffix(".olean")
            if artifact.is_file() and artifact_root not in seen:
                seen.add(artifact_root)
                roots.append(artifact_root)
            break
    return roots


def _capture_lake_environment(
    lake: str, lean_root: Path, base_environment: dict[str, str]
) -> dict[str, str]:
    """Capture Lake's environment once instead of spawning Lake per module."""

    probe = (
        "import json, os; "
        "print(json.dumps(dict(os.environ), ensure_ascii=False, sort_keys=True))"
    )
    completed = subprocess.run(
        [lake, "env", sys.executable, "-c", probe],
        cwd=lean_root,
        env=base_environment,
        text=True,
        encoding="utf-8",
        errors="replace",
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
        creationflags=(subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0),
    )
    if completed.returncode != 0:
        diagnostic = (completed.stderr or completed.stdout).strip()
        raise ValidationError(
            "lake env discovery failed: " + (diagnostic or str(completed.returncode))
        )
    try:
        payload = json.loads(completed.stdout)
    except json.JSONDecodeError as exc:
        raise ValidationError("lake env discovery returned malformed JSON") from exc
    if not isinstance(payload, dict) or not all(
        isinstance(key, str) and isinstance(value, str)
        for key, value in payload.items()
    ):
        raise ValidationError("lake env discovery returned a malformed environment")
    return payload


def _search_roots_from_environment(
    environment: dict[str, str], lean_root: Path
) -> list[Path]:
    roots = [lean_root / "b" / "lib" / "lean"]
    for raw in environment.get("LEAN_PATH", "").split(os.pathsep):
        if not raw:
            continue
        candidate = Path(raw)
        if candidate not in roots:
            roots.append(candidate)
    return roots


def _resolve_import_artifact(module: str, search_roots: Sequence[Path]) -> Path | None:
    relative = _module_path(module).with_suffix(".olean")
    for root in search_roots:
        candidate = root / relative
        if candidate.is_file():
            return candidate
    return None


def _artifact_metadata_path(artifact: Path) -> Path:
    return artifact.with_name(artifact.name + ".proof-engine-input.json")


def _artifact_lock_path(artifact: Path) -> Path:
    return artifact.with_name(artifact.name + ".proof-engine-build.lock")


def _atomic_json_write(path: Path, payload: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(
        f".{path.name}.{os.getpid()}.{threading.get_ident()}.tmp"
    )
    temporary.write_bytes(canonical_bytes(payload))
    os.replace(temporary, path)


def _pid_is_alive(pid: int) -> bool:
    if pid <= 0:
        return False
    try:
        os.kill(pid, 0)
    except OSError:
        return False
    return True


@contextmanager
def _module_build_lock(artifact: Path):
    """Serialize only the exact module; unrelated modules never share a lock."""

    lock_path = _artifact_lock_path(artifact)
    lock_path.parent.mkdir(parents=True, exist_ok=True)
    acquired = False
    for _attempt in range(2):
        try:
            descriptor = os.open(
                lock_path, os.O_CREAT | os.O_EXCL | os.O_WRONLY
            )
        except FileExistsError:
            try:
                existing = json.loads(lock_path.read_text(encoding="utf-8"))
            except (OSError, json.JSONDecodeError):
                existing = {}
            owner_pid = existing.get("pid") if isinstance(existing, dict) else None
            if isinstance(owner_pid, int) and _pid_is_alive(owner_pid):
                yield False
                return
            try:
                lock_path.unlink()
            except FileNotFoundError:
                pass
            continue
        else:
            with os.fdopen(descriptor, "w", encoding="utf-8") as handle:
                json.dump(
                    {"pid": os.getpid(), "created_at": utc_now()},
                    handle,
                    sort_keys=True,
                )
            acquired = True
            break
    if not acquired:
        yield False
        return
    try:
        yield True
    finally:
        try:
            lock_path.unlink()
        except FileNotFoundError:
            pass


def _free_memory_gib() -> float:
    if os.name == "nt":
        import ctypes

        class MemoryStatus(ctypes.Structure):
            _fields_ = [
                ("length", ctypes.c_ulong),
                ("memory_load", ctypes.c_ulong),
                ("total_physical", ctypes.c_ulonglong),
                ("available_physical", ctypes.c_ulonglong),
                ("total_page_file", ctypes.c_ulonglong),
                ("available_page_file", ctypes.c_ulonglong),
                ("total_virtual", ctypes.c_ulonglong),
                ("available_virtual", ctypes.c_ulonglong),
                ("available_extended_virtual", ctypes.c_ulonglong),
            ]

        status = MemoryStatus()
        status.length = ctypes.sizeof(MemoryStatus)
        if ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(status)):
            return status.available_physical / (1024**3)
        return float("inf")
    try:
        pages = os.sysconf("SC_AVPHYS_PAGES")
        page_size = os.sysconf("SC_PAGE_SIZE")
        return float(pages * page_size) / (1024**3)
    except (AttributeError, OSError, ValueError):
        return float("inf")


def _system_cpu_times() -> tuple[int, int] | None:
    if os.name != "nt":
        return None
    import ctypes

    class FileTime(ctypes.Structure):
        _fields_ = [("low", ctypes.c_ulong), ("high", ctypes.c_ulong)]

    idle = FileTime()
    kernel = FileTime()
    user = FileTime()
    if not ctypes.windll.kernel32.GetSystemTimes(
        ctypes.byref(idle), ctypes.byref(kernel), ctypes.byref(user)
    ):
        return None

    def value(item: FileTime) -> int:
        return (int(item.high) << 32) | int(item.low)

    return value(idle), value(kernel) + value(user)


class _ResourceGovernor:
    """Observe host pressure; never validate graph or lifecycle metadata."""

    def __init__(self, *, min_free_memory_gib: float, max_cpu_percent: float):
        self.min_free_memory_gib = min_free_memory_gib
        self.max_cpu_percent = max_cpu_percent
        self._last_cpu = _system_cpu_times()
        self.last_snapshot = {
            "free_memory_gib": round(_free_memory_gib(), 3),
            "cpu_percent": 0.0,
        }

    def ready(self) -> bool:
        current = _system_cpu_times()
        cpu_percent = 0.0
        if current is not None and self._last_cpu is not None:
            idle_delta = current[0] - self._last_cpu[0]
            total_delta = current[1] - self._last_cpu[1]
            if total_delta > 0:
                cpu_percent = max(
                    0.0, min(100.0, 100.0 * (1.0 - idle_delta / total_delta))
                )
        self._last_cpu = current
        self.last_snapshot = {
            "free_memory_gib": round(_free_memory_gib(), 3),
            "cpu_percent": round(cpu_percent, 1),
        }
        return (
            self.last_snapshot["free_memory_gib"] >= self.min_free_memory_gib
            and self.last_snapshot["cpu_percent"] <= self.max_cpu_percent
        )


def _module_input_contract(
    *,
    module: str,
    source: Path,
    imports: set[str],
    search_roots: Sequence[Path],
    lean_version: str,
    memory_mib: int,
) -> dict[str, Any]:
    import_artifacts: list[dict[str, Any]] = []
    for imported in sorted(imports):
        artifact = _resolve_import_artifact(imported, search_roots)
        import_artifacts.append(
            {
                "module": imported,
                "artifact": str(artifact) if artifact is not None else None,
                "sha256": sha256_file(artifact) if artifact is not None else None,
            }
        )
    contract = {
        "schema_version": 1,
        "module": module,
        "source_sha256": sha256_file(source),
        "direct_import_artifacts": import_artifacts,
        "lean_version": lean_version,
        "flags": ["--trust=0", "-DwarningAsError=true", f"-M{memory_mib}"],
    }
    contract["fingerprint"] = sha256_bytes(canonical_bytes(contract))
    return contract


def _load_artifact_metadata(path: Path) -> dict[str, Any] | None:
    if not path.is_file():
        return None
    try:
        payload = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return None
    return payload if isinstance(payload, dict) else None


def compile_lean_modules(
    lean_root: Path,
    modules: Sequence[str],
    *,
    memory_mib: int = 16384,
    keep_going: bool = True,
    jobs: int = 0,
    min_free_memory_gib: float = 12.0,
    max_cpu_percent: float = 90.0,
    extra_lean_paths: Sequence[Path] = (),
) -> dict[str, Any]:
    """Compile one dependency closure through one collision-safe short root.

    This is deliberately a compiler-only developer lane.  It does not claim,
    attest, promote, or mutate any Proof Engine graph/lifecycle state.  Modules
    that are independent inside the supplied closure may compile concurrently;
    the source graph and ownership model are unchanged.
    """

    lean_root = lean_root.resolve()
    if not (lean_root / "lakefile.toml").is_file() and not (
        lean_root / "lakefile.lean"
    ).is_file():
        raise ValidationError(f"Lean root has no lakefile: {lean_root}")
    if memory_mib < 1:
        raise ValidationError("Lean batch memory limit must be positive")
    if not modules:
        raise ValidationError("Lean batch compile requires at least one --module")
    if jobs < 0:
        raise ValidationError("Lean batch jobs cannot be negative")
    if min_free_memory_gib < 0:
        raise ValidationError("minimum free memory cannot be negative")
    if not 0 < max_cpu_percent <= 100:
        raise ValidationError("maximum CPU percent must be in (0, 100]")

    lake = shutil.which("lake")
    if lake is None:
        raise ValidationError("Lean batch compile requires lake on PATH")

    ordered_modules = _ordered_unique_modules(modules)
    owns_drive = False
    if os.name == "nt":
        drive, owns_drive = _acquire_subst_drive(lean_root)
    else:
        drive = None
    short_root = Path(f"{drive}\\") if drive else lean_root
    rows: list[dict[str, Any]] = []
    rows_by_module: dict[str, dict[str, Any]] = {}
    submitted: set[str] = set()
    finished: set[str] = set()
    failed_modules: set[str] = set()
    deferred_modules: set[str] = set()
    try:
        base_environment = dict(os.environ)
        base_environment["PROOF_ENGINE_ENTITY_BUILD"] = "1"
        base_environment["PROOF_ENGINE_BATCH_COMPILE"] = "1"
        external_path = os.pathsep.join(
            str(Path(path).resolve()) for path in extra_lean_paths
        )
        if external_path:
            inherited_path = base_environment.get("LEAN_PATH", "")
            base_environment["LEAN_PATH"] = os.pathsep.join(
                part for part in (external_path, inherited_path) if part
            )
        canonical_environment = _capture_lake_environment(
            lake, lean_root, base_environment
        )
        lean = shutil.which("lean", path=canonical_environment.get("PATH"))
        if lean is None:
            raise ValidationError("lake env does not expose a Lean executable")
        version_result = subprocess.run(
            [lean, "--version"],
            env=canonical_environment,
            text=True,
            encoding="utf-8",
            errors="replace",
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            check=False,
            creationflags=(subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0),
        )
        if version_result.returncode != 0:
            raise ValidationError("cannot identify the Lake-selected Lean toolchain")
        lean_version = version_result.stdout.strip()
        search_roots = _search_roots_from_environment(
            canonical_environment, lean_root
        )
        process_environment = dict(canonical_environment)
        process_environment.update(
            {
                "PROOF_ENGINE_ENTITY_BUILD": "1",
                "PROOF_ENGINE_BATCH_COMPILE": "1",
            }
        )
        # Every module in this batch is materialized under ``b/lib/lean``.
        # Lean must see that directory while compiling the next topological
        # layer; keeping it only in ``search_roots`` is sufficient for input
        # fingerprinting but not for the compiler's import resolver.
        batch_artifact_root = short_root / "b" / "lib" / "lean"
        inherited_lean_path = process_environment.get("LEAN_PATH", "")
        process_environment["LEAN_PATH"] = os.pathsep.join(
            part
            for part in (str(batch_artifact_root), inherited_lean_path)
            if part
        )
        if drive:
            process_environment["LEAN_PATH"] = process_environment.get(
                "LEAN_PATH", ""
            ).replace(str(lean_root), f"\\\\?\\{drive}")
        temporary_root = short_root / "b" / ".proof-engine-tmp"
        temporary_root.mkdir(parents=True, exist_ok=True)
        process_environment["TMP"] = str(temporary_root)
        process_environment["TEMP"] = str(temporary_root)

        sources: dict[str, Path] = {}
        imports_by_module: dict[str, set[str]] = {}
        local_dependencies: dict[str, set[str]] = {}
        module_set = set(ordered_modules)
        for module in ordered_modules:
            relative = _module_path(module)
            source = lean_root / relative.with_suffix(".lean")
            sources[module] = source
            if not source.is_file():
                imports_by_module[module] = set()
                local_dependencies[module] = set()
                continue
            imports = _source_imports(source)
            imports_by_module[module] = imports
            local_dependencies[module] = imports & module_set

        governor = _ResourceGovernor(
            min_free_memory_gib=min_free_memory_gib,
            max_cpu_percent=max_cpu_percent,
        )
        resource_pause_count = 0
        resource_pause_seconds = 0.0
        def compile_one(module: str) -> dict[str, Any]:
            relative = _module_path(module)
            source = sources[module]
            output_dir = lean_root / "b" / "lib" / "lean" / relative.parent
            output = output_dir / f"{relative.name}.olean"
            ilean = output_dir / f"{relative.name}.ilean"
            if not source.is_file():
                return {
                    "module": module,
                    "status": "failed",
                    "exit_code": None,
                    "diagnostic": (
                        "source module does not exist: "
                        f"{relative.with_suffix('.lean')}"
                    ),
                }
            output_dir.mkdir(parents=True, exist_ok=True)
            with _module_build_lock(output) as acquired:
                if not acquired:
                    return {
                        "module": module,
                        "status": "deferred",
                        "exit_code": None,
                        "diagnostic": "the exact module is already compiling",
                        "artifact": str(output),
                    }
                contract = _module_input_contract(
                    module=module,
                    source=source,
                    imports=imports_by_module[module],
                    search_roots=search_roots,
                    lean_version=lean_version,
                    memory_mib=memory_mib,
                )
                metadata_path = _artifact_metadata_path(output)
                previous = _load_artifact_metadata(metadata_path)
                if (
                    previous is not None
                    and previous.get("fingerprint") == contract["fingerprint"]
                ):
                    if (
                        previous.get("status") == "passed"
                        and output.is_file()
                        and previous.get("artifact_sha256") == sha256_file(output)
                    ):
                        return {
                            "module": module,
                            "status": "passed",
                            "exit_code": 0,
                            "artifact": str(output),
                            "diagnostic": "reused identical fresh artifact",
                            "reused_existing_artifact": True,
                            "input_fingerprint": contract["fingerprint"],
                        }
                suffix = f".{os.getpid()}.{threading.get_ident()}.tmp"
                temporary_stem = sha256_bytes(module.encode("utf-8"))[:16]
                temporary_output = temporary_root / f"{temporary_stem}.olean{suffix}"
                temporary_ilean = temporary_root / f"{temporary_stem}.ilean{suffix}"
                short_source = short_root / relative.with_suffix(".lean")
                short_output = temporary_output
                short_ilean = temporary_ilean
                command = [
                    lean,
                    _lean_output_path(short_source, short_root),
                    "-o",
                    _lean_output_path(short_output, short_root),
                    "-i",
                    _lean_output_path(short_ilean, short_root),
                    "--trust=0",
                    "-DwarningAsError=true",
                    f"-M{memory_mib}",
                ]
                started = time.monotonic()
                timed_out = False
                try:
                    completed = run_process_tree(
                        command,
                        cwd=short_root,
                        env=process_environment,
                        text=True,
                        encoding="utf-8",
                        errors="replace",
                        capture_output=True,
                        timeout=LEAN_MODULE_TIMEOUT_SECONDS,
                        check=False,
                        job_memory_limit_bytes=memory_mib * 1024 * 1024,
                    )
                except subprocess.TimeoutExpired as exc:
                    timed_out = True
                    completed = subprocess.CompletedProcess(
                        command,
                        124,
                        exc.output or "",
                        exc.stderr or "",
                    )
                duration_seconds = round(time.monotonic() - started, 3)
                combined = "\n".join(
                    part.strip()
                    for part in (completed.stdout or "", completed.stderr or "")
                    if part.strip()
                )
                if timed_out:
                    combined = (
                        "Lean compile exceeded the 60 second hard limit; "
                        "split or optimize the producer/import/cache boundary before retrying."
                        + (f"\n{combined}" if combined else "")
                    )
                row = {
                    "module": module,
                    "status": "passed" if completed.returncode == 0 else "failed",
                    "exit_code": completed.returncode,
                    "artifact": str(output),
                    "diagnostic": combined,
                    "duration_seconds": duration_seconds,
                    "input_fingerprint": contract["fingerprint"],
                    "timed_out": timed_out,
                }
                metadata = {
                    **contract,
                    "status": row["status"],
                    "exit_code": completed.returncode,
                    "diagnostic": combined[-16000:],
                    "duration_seconds": duration_seconds,
                    "recorded_at": utc_now(),
                    "timed_out": timed_out,
                }
                try:
                    if completed.returncode == 0:
                        if not temporary_output.is_file():
                            raise ValidationError(
                                f"Lean succeeded without materializing {temporary_output}"
                            )
                        os.replace(temporary_output, output)
                        if temporary_ilean.is_file():
                            os.replace(temporary_ilean, ilean)
                        metadata["artifact_sha256"] = sha256_file(output)
                    _atomic_json_write(metadata_path, metadata)
                finally:
                    for temporary in (temporary_output, temporary_ilean):
                        try:
                            temporary.unlink()
                        except FileNotFoundError:
                            pass
                return row

        max_workers = (
            len(ordered_modules) if jobs == 0 else min(jobs, len(ordered_modules))
        )
        futures: dict[Future[dict[str, Any]], str] = {}
        stop_submitting = False
        with ThreadPoolExecutor(
            max_workers=max_workers, thread_name_prefix="lean-closure"
        ) as executor:
            while len(finished) < len(ordered_modules):
                made_progress = False
                resource_paused = False
                for module in ordered_modules:
                    if module in submitted or module in finished:
                        continue
                    dependencies = local_dependencies[module]
                    if dependencies & failed_modules:
                        row = {
                            "module": module,
                            "status": "failed",
                            "exit_code": None,
                            "diagnostic": (
                                "local dependency failed: "
                                + ", ".join(sorted(dependencies & failed_modules))
                            ),
                        }
                        rows_by_module[module] = row
                        failed_modules.add(module)
                        finished.add(module)
                        made_progress = True
                        continue
                    if dependencies & deferred_modules:
                        row = {
                            "module": module,
                            "status": "deferred",
                            "exit_code": None,
                            "diagnostic": (
                                "local dependency was deferred: "
                                + ", ".join(sorted(dependencies & deferred_modules))
                            ),
                        }
                        rows_by_module[module] = row
                        deferred_modules.add(module)
                        finished.add(module)
                        made_progress = True
                        continue
                    if dependencies - finished:
                        continue
                    if stop_submitting or len(futures) >= max_workers:
                        continue
                    if not governor.ready():
                        resource_paused = True
                        break
                    future = executor.submit(compile_one, module)
                    futures[future] = module
                    submitted.add(module)
                    made_progress = True
                    # Ramp up one compiler per scheduler tick so the next CPU/
                    # memory sample observes the process that was just started.
                    break

                if futures:
                    completed_futures, _ = wait(
                        tuple(futures), timeout=0.25, return_when=FIRST_COMPLETED
                    )
                    for future in completed_futures:
                        module = futures.pop(future)
                        try:
                            row = future.result()
                        except Exception as exc:  # fail closed per exact module
                            row = {
                                "module": module,
                                "status": "failed",
                                "exit_code": None,
                                "diagnostic": f"compiler worker crashed: {exc}",
                            }
                        rows_by_module[module] = row
                        finished.add(module)
                        if row["status"] == "failed":
                            failed_modules.add(module)
                            if not keep_going:
                                stop_submitting = True
                        elif row["status"] == "deferred":
                            deferred_modules.add(module)
                        made_progress = True
                    continue

                if stop_submitting:
                    for module in ordered_modules:
                        if module not in finished:
                            rows_by_module[module] = {
                                "module": module,
                                "status": "deferred",
                                "exit_code": None,
                                "diagnostic": "not started after --fail-fast failure",
                            }
                            deferred_modules.add(module)
                            finished.add(module)
                    break

                if resource_paused:
                    paused_at = time.monotonic()
                    time.sleep(0.25)
                    resource_pause_seconds += time.monotonic() - paused_at
                    resource_pause_count += 1
                    continue

                if not made_progress:
                    unresolved = [
                        module for module in ordered_modules if module not in finished
                    ]
                    for module in unresolved:
                        rows_by_module[module] = {
                            "module": module,
                            "status": "failed",
                            "exit_code": None,
                            "diagnostic": (
                                "cycle or unresolved local dependency inside batch: "
                                + ", ".join(sorted(local_dependencies[module]))
                            ),
                        }
                        failed_modules.add(module)
                        finished.add(module)
                    break

        rows = [rows_by_module[module] for module in ordered_modules]
    finally:
        if drive and owns_drive:
            _run_subst([drive, "/D"])

    failed = sum(row["status"] == "failed" for row in rows)
    deferred = sum(row["status"] == "deferred" for row in rows)
    return {
        "schema_version": 2,
        "mode": "compiler-only-no-lifecycle-mutation",
        "lean_root": str(lean_root),
        "short_root": str(short_root),
        "memory_mib": memory_mib,
        "keep_going": keep_going,
        "jobs": max_workers,
        "admission": "compiler-resources-only",
        "min_free_memory_gib": min_free_memory_gib,
        "max_cpu_percent": max_cpu_percent,
        "extra_lean_paths": [str(Path(path).resolve()) for path in extra_lean_paths],
        "resource_pause_count": resource_pause_count,
        "resource_pause_seconds": round(resource_pause_seconds, 3),
        "last_resource_snapshot": governor.last_snapshot,
        "total": len(rows),
        "passed": len(rows) - failed - deferred,
        "failed": failed,
        "deferred": deferred,
        "results": rows,
    }


def canonicalize_compiled_entries(
    paths: ProjectPaths, result: dict[str, Any]
) -> dict[str, Any]:
    """Register every successful exact Entry artifact as kernel-only.

    The receipt binds the live manifest, every Lean source in the gate folder,
    the strict compiler contract, and Lake's canonical Entry artifact.  This
    is the automatic bookkeeping half of batch compilation; it never commits.
    """

    from .lean_graph import (
        _entity_state_lock_path,
        _entity_state_overlay_bytes,
        _entity_state_path,
        _load_config,
        _load_contract_errors,
        _load_entity_claims,
        _load_entity_status,
        _manifest_semantic_fingerprint,
    )

    config = _load_config(paths)
    lean_root = config.lean_root.resolve()
    canonicalized: list[str] = []
    skipped: list[dict[str, str]] = []
    for row in result.get("results", []):
        module = str(row.get("module", ""))
        if row.get("status") != "passed" or not module.endswith(".Entry"):
            continue
        relative = _module_path(module)
        entry_source = lean_root / relative.with_suffix(".lean")
        gate_dir = entry_source.parent
        manifest_path = gate_dir / "gate.json"
        if not manifest_path.is_file():
            skipped.append({"module": module, "reason": "gate.json is missing"})
            continue
        manifest = load_json_stable(manifest_path)
        contract = manifest.get("lean_contract") if isinstance(manifest, dict) else None
        if not isinstance(contract, dict) or contract.get("entry_module") != module:
            skipped.append({"module": module, "reason": "entry_module does not match gate.json"})
            continue
        if manifest.get("gate_kind") == "expansion":
            skipped.append({"module": module, "reason": "expansion gates cannot be canonicalized"})
            continue
        entity_id = str(manifest.get("entity_id", ""))
        close_declaration = str(contract.get("close_declaration", ""))
        gate_declaration = str(contract.get("gate_declaration", ""))
        if not entity_id or not close_declaration or not gate_declaration:
            skipped.append({"module": module, "reason": "Lean contract is incomplete"})
            continue
        artifact = lean_root / "b" / "lib" / "lean" / relative.with_suffix(".olean")
        ilean = lean_root / "b" / "lib" / "lean" / relative.with_suffix(".ilean")
        if not artifact.is_file():
            skipped.append({"module": module, "reason": "canonical .olean is missing"})
            continue
        source_paths = sorted(gate_dir.glob("*.lean"))
        input_paths = [*source_paths, manifest_path]
        inputs = [
            {
                "path": project_relative(paths.root, source).replace("\\", "/"),
                "sha256": sha256_file(source),
                "forbidden_tokens": ["sorry", "admit", "axiom"],
            }
            for source in input_paths
        ]
        check_id = "CHECK-" + (entity_id[4:] if entity_id.startswith("ENT-") else entity_id)
        check = {
            "id": check_id,
            "kind": "formalization",
            "cwd": project_relative(paths.root, lean_root).replace("\\", "/"),
            "command": ["proof-engine", "lean", "batch-compile", "--module", module],
            "inputs": inputs,
            "assumptions": ["propext", "Classical.choice", "Quot.sound"],
            "required_exit_code": 0,
            "required_stdout_regex": (
                "(?s)(?:does not depend on any axioms|depends on axioms:\\s*\\["
                "(?:(?:propext|Classical\\.choice|Quot\\.sound)(?:,\\s*)?)*\\])"
            ),
            "timeout_seconds": 1200,
        }
        check_sha256 = sha256_bytes(canonical_bytes(check))
        importable_artifact = {
            "module": module,
            "entry_source_path": project_relative(paths.root, entry_source).replace("\\", "/"),
            "entry_source_sha256": sha256_file(entry_source),
            "olean_path": project_relative(paths.root, artifact).replace("\\", "/"),
            "olean_sha256": sha256_file(artifact),
        }
        if ilean.is_file():
            importable_artifact.update(
                {
                    "ilean_path": project_relative(paths.root, ilean).replace("\\", "/"),
                    "ilean_sha256": sha256_file(ilean),
                }
            )
        receipt_path = gate_dir / "kernel-receipt.json"
        receipt = {
            "schema_version": 1,
            "entity_id": entity_id,
            "semantic_fingerprint": _manifest_semantic_fingerprint(manifest),
            "manifest_sha256": sha256_file(manifest_path),
            "close_declaration": close_declaration,
            "source_hashes": {item["path"]: item["sha256"] for item in inputs},
            "check_sha256": check_sha256,
            "input_sha256s": {item["path"]: item["sha256"] for item in inputs},
            "formalization_check_contract": check,
            "formalization_check": {
                "check_id": check_id,
                "exit_code": 0,
                "mode": "strict-batch-compile",
            },
            "importable_artifact": importable_artifact,
            "declared_axioms": check["assumptions"],
            "verified_by": "proof-engine-batch-compile",
            "verified_at": utc_now(),
        }
        receipt_bytes = canonical_bytes(receipt)
        with registry_lock(paths.engine_dir / "lean-batch-canonicalize.lock.json"):
            checks_payload = load_json_stable(paths.checks)
            checks = checks_payload.get("checks") if isinstance(checks_payload, dict) else None
            if not isinstance(checks, list):
                raise ValidationError("formalization check registry is malformed")
            checks_payload["checks"] = [
                existing
                for existing in checks
                if not (isinstance(existing, dict) and existing.get("id") == check_id)
            ] + [check]
            checks_payload["checks"].sort(key=lambda item: str(item.get("id", "")))
            with registry_lock(_entity_state_lock_path(config, entity_id)):
                statuses = _load_entity_status(config)
                claims = _load_entity_claims(config)
                errors = _load_contract_errors(paths)
                current = statuses.get(entity_id)
                active_errors = [
                    error
                    for error in errors.values()
                    if error.get("entity_id") == entity_id
                    and error.get("status") not in {"resolved", "retired"}
                ]
                dependency_ids = [
                    str(dependency.get("entity_id", ""))
                    for dependency in manifest.get("dependencies", [])
                    if isinstance(dependency, dict)
                ]
                nonkernel_dependencies = [
                    dependency
                    for dependency in dependency_ids
                    if statuses.get(dependency, {}).get("state") != "kernel-only"
                ]
                if (
                    isinstance(current, dict)
                    and current.get("state") == "needs-correction"
                ) or active_errors or nonkernel_dependencies:
                    reasons = []
                    if isinstance(current, dict) and current.get("state") == "needs-correction":
                        reasons.append("entity needs correction")
                    if active_errors:
                        reasons.append("entity has an active contract error")
                    if nonkernel_dependencies:
                        reasons.append(
                            "dependencies are not kernel-only: "
                            + ", ".join(nonkernel_dependencies)
                        )
                    skipped.append({"module": module, "reason": "; ".join(reasons)})
                    continue
                status = {
                    "state": "kernel-only",
                    "close_declaration": close_declaration,
                    "canonicalization_origin": "strict-batch-compile",
                    "kernel_evidence": {
                        "check_id": check_id,
                        "receipt_path": project_relative(paths.root, receipt_path).replace("\\", "/"),
                        "receipt_sha256": sha256_bytes(receipt_bytes),
                    },
                }
                statuses[entity_id] = status
                atomic_write_batch(
                    {
                        paths.checks: canonical_bytes(checks_payload),
                        receipt_path: receipt_bytes,
                        _entity_state_path(config, entity_id): _entity_state_overlay_bytes(
                            config,
                            entity_id=entity_id,
                            claims=claims,
                            statuses=statuses,
                            errors=errors,
                        ),
                    },
                    commit_last=_entity_state_path(config, entity_id),
                )
        row["canonicalization"] = "kernel-only"
        row["entity_id"] = entity_id
        canonicalized.append(entity_id)
    result["canonicalized"] = canonicalized
    result["canonicalized_count"] = len(canonicalized)
    result["canonicalization_skipped"] = skipped
    return result


def adopt_existing_modules(lean_root: Path, modules: Sequence[str]) -> dict[str, Any]:
    """Prepare fresh canonical artifacts for registration without recompiling."""

    lean_root = lean_root.resolve()
    rows: list[dict[str, Any]] = []
    for module in modules:
        relative = _module_path(module)
        source = lean_root / relative.with_suffix(".lean")
        artifact = lean_root / "b" / "lib" / "lean" / relative.with_suffix(".olean")
        diagnostic = ""
        passed = source.is_file() and artifact.is_file()
        if passed and artifact.stat().st_mtime_ns < source.stat().st_mtime_ns:
            passed = False
            diagnostic = "canonical .olean is older than the Entry source"
        elif not source.is_file():
            diagnostic = "source module does not exist"
        elif not artifact.is_file():
            diagnostic = "canonical .olean is missing"
        rows.append(
            {
                "module": module,
                "status": "passed" if passed else "failed",
                "exit_code": 0 if passed else None,
                "artifact": str(artifact),
                "diagnostic": diagnostic,
                "reused_existing_artifact": passed,
            }
        )
    failed = sum(row["status"] == "failed" for row in rows)
    return {
        "schema_version": 1,
        "mode": "adopt-existing-canonical-artifact",
        "lean_root": str(lean_root),
        "short_root": "not-required",
        "memory_mib": None,
        "keep_going": True,
        "total": len(rows),
        "passed": len(rows) - failed,
        "failed": failed,
        "results": rows,
    }


def render_batch_result(result: dict[str, Any], *, as_json: bool) -> str:
    if as_json:
        return json.dumps(result, indent=2, sort_keys=True, ensure_ascii=False)
    lines = [
        "Lean batch compile: "
        f"passed={result['passed']} failed={result['failed']} "
        f"deferred={result.get('deferred', 0)} total={result['total']} "
        f"canonicalized={result.get('canonicalized_count', 0)} "
        f"short_root={result['short_root']}"
    ]
    for row in result["results"]:
        lines.append(f"{row['status'].upper()} {row['module']}")
        if row["status"] in {"failed", "deferred"} and row.get("diagnostic"):
            lines.append(str(row["diagnostic"]))
    return "\n".join(lines)
