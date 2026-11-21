from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

from .errors import ConflictError, ValidationError
from .io import (
    atomic_write_batch,
    canonical_bytes,
    load_json,
    sha256_bytes,
    sha256_file,
    resolve_inside,
    utc_now,
)
from .version import __version__
from .personal_config import section as personal_section


DEFAULT_ORIGIN = "crabsatellite/proof-engine-infrastructure"


def _config(
    project_id: str,
    origin: str,
    *,
    allowed_check_kinds: list[str] | None = None,
    forbidden_input_prefixes: list[str] | None = None,
    semantic_interface_mode: str = "enforce",
) -> dict[str, Any]:
    if semantic_interface_mode not in {"off", "audit", "enforce"}:
        raise ValidationError(
            "semantic_interface_mode must be off, audit, or enforce"
        )
    effective_check_kinds = allowed_check_kinds or [
        "formalization",
        "certificate",
        "sat",
        "script",
    ]
    return {
        "schema_version": 1,
        "project_id": project_id,
        "engine": {"origin": origin, "channel": "stable", "update_policy": personal_section("release").get("update_policy", "pinned")},
        "paths": {
            "graph": "data/graph.json",
            "references": "data/references.json",
            "definitions": "data/definitions.json",
            "checks": "data/checks.json",
            "bindings": "data/bindings.json",
            "strengths": "data/strengths.json",
            "scopes": "data/scopes.json",
            "resources": "data/resources.json",
            "routes": "data/routes.json",
            "build": "build.json",
            "generated_dir": "generated",
            "transitions_dir": "transitions",
            "workspaces_dir": "workspaces",
        },
        "policy": {
            "required_evidence": {
                "references": True,
                "checks": True,
                "bindings": True,
                "strengths": True,
                "scopes": True,
                "resources": True,
                "routes": True,
            },
            "allowed_assumptions": ["propext", "Classical.choice", "Quot.sound"],
            "allowed_check_kinds": effective_check_kinds,
            "positive_required_check_kinds": [],
            "positive_required_any_check_kinds": [
                kind
                for kind in ("formalization", "sat")
                if kind in effective_check_kinds
            ],
            "assertion_evidence_policy": {
                "root": {
                    "required": True,
                    "allowed_modes": ["declared-input", "machine"],
                },
                "positive": {
                    "required": True,
                    "allowed_modes": ["machine"],
                },
                "negative": {
                    "required": True,
                    "allowed_modes": ["machine"],
                },
            },
            "independent_review_policy": {
                "enabled": True,
            },
            "kernel_composition_policy": {
                "mode": "enforce",
            },
            "definition_gate_policy": {
                "mode": "enforce",
                "revoked_edge_ids": [],
                "revoked_definition_ids": [],
                "revoked_reference_ids": [],
                "required_edge_statuses": ["candidate", "earned"],
                "required_edge_ids": [],
                "required_route_statuses": ["candidate", "earned"],
                "required_route_ids": [],
                "required_route_edge_ids": [],
                "required_reference_ids": [],
                "required_check_ids": [],
            },
            "analytic_integrity_policy": {
                "mode": "off",
                "require_predicate_transition_ledger": False,
                "required_edge_ids": [],
                "required_route_statuses": ["active", "candidate", "earned"],
            },
            "analytic_object_contract_policy": {
                "mode": "off",
                "required_check_ids": [],
                "required_edge_ids": [],
                "required_joint_predicate_check_ids": [],
                "required_estimate_domain_check_ids": [],
                "required_coordinate_consumption_check_ids": [],
                "required_reference_hypothesis_mapping_check_ids": [],
                "required_reference_variable_role_mapping_check_ids": [],
                "promoted_edge_statuses": ["candidate", "earned"],
                "require_coefficient_claims": False,
            },
            "lean_artifact_policy": {
                "allowed_lake_build_roots": [],
            },
            "semantic_interface_policy": {
                "mode": semantic_interface_mode,
                "required_check_kinds": ["formalization", "sat"],
                "allowed_positive_reference_kinds": [
                    "formal-library-exact",
                    "machine-certificate-exact",
                    "published-source-exact",
                ],
                "forbidden_reference_source_suffixes": [
                    "ATTACK_NOTES.tex",
                    "README.md",
                    "WORK.md",
                    "ledger.json",
                    "status.json",
                ],
                "require_reference_source_extract": True,
                "require_reference_review": True,
            },
            "forbidden_input_prefixes": forbidden_input_prefixes or [],
            "max_parallel_registered_checks": 2,
            "registered_check_lock_timeout_seconds": 7200,
            "require_binding_source": True,
            "require_reference_contracts": True,
            "require_attribution": False,
            "require_branch_exhaustion": True,
            "require_route_lineage": True,
            "route_fingerprint_fields": ["object", "transform", "interface", "failure"],
            "publication_rule": (
                "Research closure and public/kernel-only closure are separate states. "
                "An earned research edge may retain only explicitly declared taint."
            ),
        },
    }


def _graph(project_id: str, root_claim: str, target_claim: str) -> dict[str, Any]:
    return {
        "schema_version": 1,
        "graph_id": f"{project_id}-proof-graph",
        "target_claim_id": target_claim,
        "root_claim_ids": [root_claim],
        "claims": [
            {
                "id": root_claim,
                "title": "Declared background inputs",
                "kind": "root",
                "root_role": "explicit-hypothesis",
                "semantic_profile": {
                    "object": "PROJECT-OBJECT",
                    "scope": "declared-background",
                    "normalization": "project-canonical",
                },
            },
            {
                "id": target_claim,
                "title": "Project target theorem",
                "kind": "target",
                "semantic_profile": {
                    "object": "PROJECT-OBJECT",
                    "scope": "exact-project-target",
                    "normalization": "project-canonical",
                },
            },
        ],
        "edges": [
            {
                "id": "EDGE-TARGET",
                "title": "Close the exact project target",
                "inputs": [root_claim],
                "output": target_claim,
                "status": "unclaimed",
                "owner": None,
                "acceptance": (
                    "Prove the exact target claim from the declared inputs without "
                    "strengthening the problem, weakening the conclusion, or changing "
                    "the mathematical object or normalization."
                ),
                "workspace": ".proof-engine/workspaces/EDGE-TARGET",
                "taint": [],
                "evidence": {
                    "references": [],
                    "checks": [],
                    "bindings": [],
                    "strengths": [],
                    "scopes": [],
                    "resources": [],
                    "routes": [],
                },
            }
        ],
        "close_rule": (
            "The target is closed exactly when reachable from root claims through "
            "earned hyperedges. Only an atomic candidate-to-earned transition can "
            "add earned reachability."
        ),
    }


def _initial_data(
    project_id: str,
    root_claim: str,
    target_claim: str,
    origin: str,
    *,
    allowed_check_kinds: list[str] | None = None,
    forbidden_input_prefixes: list[str] | None = None,
    semantic_interface_mode: str = "enforce",
) -> dict[str, bytes]:
    return {
        ".proof-engine/config.json": canonical_bytes(
            _config(
                project_id,
                origin,
                allowed_check_kinds=allowed_check_kinds,
                forbidden_input_prefixes=forbidden_input_prefixes,
                semantic_interface_mode=semantic_interface_mode,
            )
        ),
        ".proof-engine/data/graph.json": canonical_bytes(
            _graph(project_id, root_claim, target_claim)
        ),
        ".proof-engine/data/references.json": canonical_bytes(
            {"schema_version": 1, "references": []}
        ),
        ".proof-engine/data/definitions.json": canonical_bytes(
            {"schema_version": 1, "definitions": [], "contracts": []}
        ),
        ".proof-engine/data/checks.json": canonical_bytes(
            {"schema_version": 1, "checks": []}
        ),
        ".proof-engine/data/bindings.json": canonical_bytes(
            {"schema_version": 1, "bindings": []}
        ),
        ".proof-engine/data/strengths.json": canonical_bytes(
            {"schema_version": 1, "strengths": []}
        ),
        ".proof-engine/data/scopes.json": canonical_bytes(
            {"schema_version": 1, "scopes": []}
        ),
        ".proof-engine/data/resources.json": canonical_bytes(
            {"schema_version": 1, "resources": [], "consumptions": []}
        ),
        ".proof-engine/data/routes.json": canonical_bytes(
            {"schema_version": 1, "routes": []}
        ),
        ".proof-engine/build.json": canonical_bytes(
            {"schema_version": 1, "required_documents": [], "steps": []}
        ),
    }


def _launcher() -> bytes:
    return b"""from pathlib import Path\nimport sys\n\nsys.dont_write_bytecode = True\nHERE = Path(__file__).resolve().parent\nsys.path.insert(0, str(HERE / \"runtime\"))\nfrom proof_engine.cli import main\n\nif __name__ == \"__main__\":\n    raise SystemExit(main())\n"""


def _powershell_launcher() -> bytes:
    return b"""$ErrorActionPreference = \"Stop\"\n$ProjectRoot = Split-Path -Parent $MyInvocation.MyCommand.Path\n$Python = @(Get-Command python -CommandType Application -ErrorAction Stop)[0].Source\n$PreviousErrorActionPreference = $ErrorActionPreference\n$NativePreference = Get-Variable PSNativeCommandUseErrorActionPreference -ErrorAction SilentlyContinue\nif ($null -ne $NativePreference) {\n    $PreviousNativePreference = $NativePreference.Value\n    $PSNativeCommandUseErrorActionPreference = $false\n}\ntry {\n    $ErrorActionPreference = \"Continue\"\n    & $Python \"$ProjectRoot\\.proof-engine\\proof-engine.py\" --project $ProjectRoot @args\n    $ExitCode = $LASTEXITCODE\n} finally {\n    $ErrorActionPreference = $PreviousErrorActionPreference\n    if ($null -ne $NativePreference) {\n        $PSNativeCommandUseErrorActionPreference = $PreviousNativePreference\n    }\n}\nexit $ExitCode\n"""


def _cmd_launcher() -> bytes:
    return b"""@echo off\npython \"%~dp0.proof-engine\\proof-engine.py\" --project \"%~dp0\" %*\nexit /b %errorlevel%\n"""


def _update_launcher() -> bytes:
    return b"""$ErrorActionPreference = \"Stop\"\n$ProjectRoot = Split-Path -Parent $PSScriptRoot\n& \"$ProjectRoot\\proof-engine.ps1\" update @args\nexit $LASTEXITCODE\n"""


def _runtime_files() -> dict[str, bytes]:
    package = Path(__file__).resolve().parent
    result: dict[str, bytes] = {}
    for path in sorted(package.glob("*.py")):
        result[f".proof-engine/runtime/proof_engine/{path.name}"] = path.read_bytes()
    result[".proof-engine/LICENSE"] = (package / "LICENSE").read_bytes()
    result[".proof-engine/runtime/proof_engine/LICENSE"] = result[".proof-engine/LICENSE"]
    result[".proof-engine/proof-engine.py"] = _launcher()
    result[".proof-engine/.gitignore"] = (
        b"registry.lock.json\n"
        b"cache/\n"
        b"**/__pycache__/\n"
        b"*.py[cod]\n"
        b"data/.lean-plan-lock.json.*\n"
        b"generated/.lean-live-manifest-index.json.*\n"
        b"generated/lean-live-manifest-index.json\n"
        b"generated/_*\n"
        b"tmp-*\n"
    )
    result[".proof-engine/update.ps1"] = _update_launcher()
    result["proof-engine.ps1"] = _powershell_launcher()
    result["proof-engine.cmd"] = _cmd_launcher()
    return result


def _migrate_managed_runtime_check_inputs(
    target: Path,
    config: dict[str, Any],
    old_managed: dict[str, Any],
    incoming: dict[str, bytes],
    *,
    adopt_managed_runtime: bool = False,
) -> tuple[Path | None, dict[str, Any] | None, list[dict[str, str]]]:
    """Re-pin check inputs that intentionally name managed runtime files.

    A registered check may include Proof Engine source as part of its audited
    object.  Once an explicit runtime update replaces that managed file, the
    old input digest is necessarily stale.  Refresh only paths which are in
    both the previous and incoming managed-file manifests, and only while the
    currently installed bytes still match the previous managed manifest.  No
    project-owned mathematical input is eligible for this migration.
    """

    paths = config.get("paths")
    if not isinstance(paths, dict):
        return None, None, []
    checks_relative = paths.get("checks")
    if not isinstance(checks_relative, str) or not checks_relative:
        return None, None, []
    engine_dir = target / ".proof-engine"
    checks_path = resolve_inside(engine_dir, checks_relative)
    if not checks_path.is_file():
        return None, None, []
    payload = load_json(checks_path)
    if not isinstance(payload, dict) or payload.get("schema_version") != 1:
        raise ValidationError("checks registry is malformed during runtime update")
    checks = payload.get("checks")
    if not isinstance(checks, list):
        raise ValidationError("checks registry has no checks array during runtime update")

    migrations: list[dict[str, str]] = []
    for check in checks:
        if not isinstance(check, dict):
            continue
        check_id = check.get("id")
        inputs = check.get("inputs")
        if not isinstance(check_id, str) or not isinstance(inputs, list):
            continue
        for item in inputs:
            if not isinstance(item, dict):
                continue
            relative = item.get("path")
            pinned = item.get("sha256")
            if (
                not isinstance(relative, str)
                or relative not in old_managed
                or relative not in incoming
                or not isinstance(pinned, str)
            ):
                continue
            installed_path = target / relative
            previous_managed = old_managed.get(relative)
            if not isinstance(previous_managed, str) or not installed_path.is_file():
                continue
            installed_matches_previous = sha256_file(installed_path) == previous_managed
            if not installed_matches_previous and not adopt_managed_runtime:
                # The ordinary managed-runtime conflict audit owns this case.
                continue
            new_digest = sha256_bytes(incoming[relative])
            if pinned == new_digest:
                continue
            item["sha256"] = new_digest
            migrations.append(
                {
                    "check_id": check_id,
                    "path": relative,
                    "previous_pinned_sha256": pinned,
                    "new_pinned_sha256": new_digest,
                }
            )
    return checks_path, payload, sorted(
        migrations, key=lambda item: (item["check_id"], item["path"])
    )


def install_project(
    target: Path,
    *,
    project_id: str | None = None,
    root_claim: str = "CLAIM-ROOT",
    target_claim: str = "CLAIM-TARGET",
    origin: str = DEFAULT_ORIGIN,
    update_only: bool = False,
    allowed_check_kinds: list[str] | None = None,
    forbidden_input_prefixes: list[str] | None = None,
    semantic_interface_mode: str = "enforce",
    initial_data: dict[str, bytes] | None = None,
    adopt_managed_runtime: bool = False,
) -> dict[str, Any]:
    target = target.resolve()
    target.mkdir(parents=True, exist_ok=True)
    config_path = target / ".proof-engine" / "config.json"
    install_path = target / ".proof-engine" / "install.json"
    existing_record: dict[str, Any] | None = None
    if install_path.is_file():
        value = load_json(install_path)
        if not isinstance(value, dict):
            raise ValidationError("install.json must be an object")
        existing_record = value
    if update_only and not config_path.is_file():
        raise ValidationError("--update requires an already imported project")
    if adopt_managed_runtime and not update_only:
        raise ValidationError("managed runtime adoption is allowed only with --update")
    if config_path.is_file():
        config = load_json(config_path)
        if not isinstance(config, dict) or config.get("schema_version") != 1:
            raise ValidationError("existing proof-engine config is invalid")
        project_id = str(config.get("project_id", ""))
        if not project_id:
            raise ValidationError("existing proof-engine config has no project_id")
    elif not project_id:
        project_id = target.name

    incoming = _runtime_files()
    old_managed = (existing_record or {}).get("managed_files", {})
    if not isinstance(old_managed, dict):
        raise ValidationError("install.json managed_files must be an object")
    conflicts: list[str] = []
    adopted_files: list[dict[str, str]] = []
    for relative, payload in incoming.items():
        path = target / relative
        if not path.exists():
            continue
        current = sha256_file(path)
        expected_old = old_managed.get(relative)
        new = sha256_bytes(payload)
        if expected_old is None and current != new:
            if adopt_managed_runtime:
                adopted_files.append(
                    {"path": relative, "previous_sha256": current, "new_sha256": new}
                )
            else:
                conflicts.append(f"{relative} is unrelated to the managed runtime")
        elif expected_old is not None and current != expected_old and current != new:
            if adopt_managed_runtime:
                adopted_files.append(
                    {"path": relative, "previous_sha256": current, "new_sha256": new}
                )
            else:
                conflicts.append(f"{relative} was locally modified")
    obsolete: list[Path] = []
    for relative, expected_old in old_managed.items():
        if relative in incoming:
            continue
        path = target / relative
        if not path.exists():
            continue
        if sha256_file(path) != expected_old:
            if not adopt_managed_runtime:
                conflicts.append(f"obsolete managed file {relative} was locally modified")
        else:
            obsolete.append(path)
    if conflicts:
        raise ConflictError("runtime update refused:\n- " + "\n- ".join(conflicts))

    writes = {target / relative: payload for relative, payload in incoming.items()}
    if adopted_files:
        old_version = str((existing_record or {}).get("version", "unknown"))
        receipt_name = (
            f"runtime-adoption-{old_version}-to-{__version__}.json".replace("/", "-")
        )
        receipt_path = target / ".proof-engine" / "migration" / receipt_name
        writes[receipt_path] = canonical_bytes(
            {
                "schema_version": 1,
                "old_version": old_version,
                "new_version": __version__,
                "adopted_at": utc_now(),
                "scope": "managed-runtime-only",
                "project_data_preserved": True,
                "adopted_files": sorted(adopted_files, key=lambda item: item["path"]),
            }
        )
    if not config_path.is_file():
        payloads = initial_data or _initial_data(
            project_id,
            root_claim,
            target_claim,
            origin,
            allowed_check_kinds=allowed_check_kinds,
            forbidden_input_prefixes=forbidden_input_prefixes,
            semantic_interface_mode=semantic_interface_mode,
        )
        if ".proof-engine/config.json" not in payloads:
            raise ValidationError("initial_data must include .proof-engine/config.json")
        if ".proof-engine/data/definitions.json" not in payloads:
            payloads = {
                **payloads,
                ".proof-engine/data/definitions.json": canonical_bytes(
                    {"schema_version": 1, "definitions": [], "contracts": []}
                ),
            }
        for relative, payload in payloads.items():
            path = target / relative
            if path.exists():
                raise ConflictError(f"initial import refuses to overwrite {relative}")
            writes[path] = payload
    else:
        # Definition gates are project data, not managed runtime bytes.  A
        # runtime upgrade may add the empty append-only registry, but never
        # replaces an existing registry or rewrites a project's policy.
        definitions_path = target / ".proof-engine" / "data" / "definitions.json"
        if not definitions_path.exists():
            writes[definitions_path] = canonical_bytes(
                {"schema_version": 1, "definitions": [], "contracts": []}
            )

        checks_path, checks_payload, check_migrations = (
            _migrate_managed_runtime_check_inputs(
                target,
                config,
                old_managed,
                incoming,
                adopt_managed_runtime=adopt_managed_runtime,
            )
        )
        if checks_path is not None and checks_payload is not None and check_migrations:
            writes[checks_path] = canonical_bytes(checks_payload)

    managed_hashes = {
        relative: sha256_bytes(payload) for relative, payload in sorted(incoming.items())
    }
    record = {
        "schema_version": 1,
        "package": "proof-engine-infrastructure",
        "version": __version__,
        "origin": origin,
        "installed_at": utc_now(),
        "managed_files": managed_hashes,
        "migrated_managed_check_inputs": (
            check_migrations if config_path.is_file() else []
        ),
        "data_policy": (
            "Runtime updates manage only managed_files. config.json, data/, "
            "workspaces/, transitions/, and generated/ are project-owned."
        ),
    }
    writes[install_path] = canonical_bytes(record)
    atomic_write_batch(writes, commit_last=install_path)
    for path in obsolete:
        path.unlink(missing_ok=True)
    for relative in (
        ".proof-engine/generated",
        ".proof-engine/transitions/pending",
        ".proof-engine/transitions/receipts",
        ".proof-engine/workspaces/EDGE-TARGET",
    ):
        (target / relative).mkdir(parents=True, exist_ok=True)
    return record


def _origin_slug(origin: str) -> str:
    value = origin.strip().removesuffix(".git").rstrip("/")
    for prefix in ("https://github.com/", "git@github.com:"):
        if value.startswith(prefix):
            value = value[len(prefix) :]
    if value.count("/") != 1:
        raise ValidationError(f"unsupported GitHub origin: {origin}")
    return value


def require_latest_release(project_root: Path) -> str:
    """Fail closed unless the installed runtime is the latest stable release."""
    install = load_json(project_root / ".proof-engine" / "install.json")
    installed_version = str(install.get("version", ""))
    if installed_version != __version__:
        raise ValidationError(
            "latest-release gate found an inconsistent installation: "
            f"install.json records {installed_version or '<missing>'}, while the "
            f"loaded runtime is {__version__}; run .\\proof-engine.ps1 update"
        )
    config_path = project_root / ".proof-engine" / "config.json"
    config = load_json(config_path) if config_path.is_file() else {}
    policy = config.get("engine", {}).get("update_policy", personal_section("release").get("update_policy", "pinned"))
    if policy not in {"pinned", "latest"}:
        raise ValidationError("engine.update_policy must be pinned or latest")
    if policy == "pinned":
        managed = install.get("managed_files")
        if not isinstance(managed, dict) or not managed:
            raise ValidationError("Pinned runtime requires a managed file inventory")
        for relative, expected in managed.items():
            path = resolve_inside(project_root, relative)
            if not path.is_file() or sha256_file(path) != expected:
                raise ValidationError("Pinned managed runtime is missing or drifted")
        return f"v{__version__}"
    origin = str(install.get("origin", DEFAULT_ORIGIN))
    slug = _origin_slug(origin)
    completed = subprocess.run(
        [
            "gh",
            "release",
            "view",
            "--repo",
            slug,
            "--json",
            "tagName",
            "--jq",
            ".tagName",
        ],
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        check=False,
    )
    if completed.returncode != 0:
        detail = completed.stderr.strip() or completed.stdout.strip() or "no detail"
        raise ValidationError(
            "latest-release gate could not verify the remote stable release for "
            f"{slug}: {detail}; build is blocked until the release can be checked"
        )
    latest = completed.stdout.strip()
    expected = f"v{__version__}"
    if latest != expected:
        raise ValidationError(
            "latest-release gate rejected this runtime: "
            f"installed {expected}, remote stable release {latest or '<empty>'}; "
            "run .\\proof-engine.ps1 update, then rebuild"
        )
    return latest


def update_from_github(project_root: Path, ref: str | None = None) -> str:
    install = load_json(project_root / ".proof-engine" / "install.json")
    origin = str(install.get("origin", DEFAULT_ORIGIN))
    slug = _origin_slug(origin)
    if ref is None:
        command = [
            "gh",
            "release",
            "view",
            "--repo",
            slug,
            "--json",
            "tagName",
            "--jq",
            ".tagName",
        ]
        completed = subprocess.run(
            command,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            check=False,
        )
        if completed.returncode != 0:
            raise ValidationError(f"could not resolve latest release: {completed.stderr.strip()}")
        ref = completed.stdout.strip()
    if not ref:
        raise ValidationError("resolved update ref is empty")
    with tempfile.TemporaryDirectory(prefix="proof-engine-update-") as raw_temp:
        checkout = Path(raw_temp) / "source"
        clone = subprocess.run(
            [
                "gh",
                "repo",
                "clone",
                slug,
                str(checkout),
                "--",
                "--depth",
                "1",
                "--branch",
                ref,
            ],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            check=False,
        )
        if clone.returncode != 0:
            raise ValidationError(f"could not download {slug}@{ref}: {clone.stderr.strip()}")
        install_script = checkout / "scripts" / "install.py"
        completed = subprocess.run(
            [
                sys.executable,
                str(install_script),
                "--target",
                str(project_root),
                "--update",
                "--origin",
                slug,
            ],
            stdin=subprocess.DEVNULL,
            check=False,
        )
        if completed.returncode != 0:
            raise ValidationError(f"proof-engine update installer exited {completed.returncode}")
    return ref
