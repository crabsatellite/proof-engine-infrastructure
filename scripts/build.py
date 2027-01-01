from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
try:
    import tomllib
except ModuleNotFoundError:
    import tomli as tomllib
import os
import zipfile
import tempfile
from pathlib import Path


REPO = Path(__file__).resolve().parents[1]
BASELINE = REPO / "release-baseline.json"

CORE_TESTS = [
    "tests.test_benzel_replay",
    "tests.test_analytic_integrity",
    "tests.test_model",
    "tests.test_build_resources",
    "tests.test_incremental_checks",
    "tests.test_sat_gate",
    "tests.test_semantic_interfaces",
    "tests.test_research_base",
    "tests.test_negative_evidence",
    "tests.test_positive_evidence",
    "tests.test_local_policy",
    "tests.test_latest_release_gate",
    "tests.test_process_tree",
    "tests.test_retirement_cleanup",
    "tests.test_definition_evidence_scope",
    "tests.test_trust_defaults",
    "tests.test_lean_graph.LeanSemanticEntityTest.test_exact_duplicate_is_consumed_quarantined_and_notifies_old_owner",
    "tests.test_lean_graph.LeanSemanticEntityTest.test_eq_symmetry_retirement_records_adapter_in_consumer_recipe",
    "tests.test_lean_graph.ProjectionConsumerBoundaryTest",
    "tests.test_lean_graph.LeanSemanticEntityTest.test_basis_signature_cannot_hide_a_one_off_semantic_object",
    "tests.test_lean_graph.LeanSemanticEntityTest.test_stale_optional_attestation_is_not_exposed_as_current",
    "tests.test_lean_graph.LeanSemanticEntityTest.test_atomic_gate_without_fresh_agent_attestation_requires_review",
    "tests.test_lean_graph.LeanSemanticEntityTest.test_kernelization_claim_rejects_stale_planning_attestation",
    "tests.test_cli.CliTest.test_machine_assertion_refresh_rejects_earned_edge",
    "tests.test_cli.CliTest.test_legacy_machine_scripts_may_verify_references_without_policy",
    "tests.test_cli.CliTest.test_definition_gate_parses_contract_revocations_fail_closed",
    "tests.test_cli.CliTest.test_revoked_edges_cannot_reenter_a_positive_lifecycle",
    "tests.test_cli.CliTest.test_immutable_definition_gate_is_complete_and_fail_closed",
    "tests.test_cli.CliTest.test_v2_claim_guards_block_hidden_division_and_open_output_promotion",
    "tests.test_cli.CliTest.test_legacy_draft_build_materializes_importable_exact_modules",
    "tests.test_cli.CliTest.test_reference_refresh_repins_bytes_and_preserves_semantics",
    "tests.test_cli.CliTest.test_reference_refresh_rejects_anchor_drift",
    "tests.test_cli.CliTest.test_route_refresh_repins_evidence_without_semantic_drift",
    "tests.test_engine.EngineTest.test_runtime_update_repins_only_managed_runtime_check_inputs",
    "tests.test_engine.EngineTest.test_runtime_adoption_repins_managed_check_input_after_local_drift",
    "tests.test_lean_graph.DeclarationHeaderTest.test_parameter_prefix_ignores_doc_comments_and_modifiers",
    "tests.test_lean_graph.DeclarationHeaderTest.test_lake_configuration_sources_are_not_proof_modules",
    "tests.test_lean_graph.DeclarationHeaderTest.test_external_lake_build_root_requires_exact_allowlist",
    "tests.test_lean_graph.LeanSemanticEntityTest.test_entity_work_claim_is_exclusive_visible_and_releasable",
    "tests.test_lean_graph.LeanSemanticEntityTest.test_operational_frontier_keeps_snapshot_age_out_of_work_phases",
    "tests.test_lean_graph.LeanSemanticEntityTest.test_missing_attestation_creates_review_task_and_blocks_kernelization",
    "tests.test_lean_graph.LeanSemanticEntityTest.test_work_next_rejects_component_drift_seen_by_claim_admission",
    "tests.test_lean_graph.LeanSemanticEntityTest.test_completed_composite_keeps_owner_on_dependency_corridor",
    "tests.test_lean_graph.LeanSemanticEntityTest.test_unowned_root_correction_does_not_mutex_independent_claims",
    "tests.test_lean_graph.LeanSemanticEntityTest.test_claim_scope_ignores_ambient_component_drift_but_rejects_local_drift",
    "tests.test_lean_graph.LeanSemanticEntityTest.test_focused_build_ignores_missing_frozen_manifest_outside_claim_closure",
]


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def code_sha256() -> str:
    paths: list[Path] = [REPO / "pyproject.toml"]
    for relative in ("src", "scripts", "tests"):
        paths.extend(
            path
            for path in (REPO / relative).rglob("*")
            if path.is_file() and "__pycache__" not in path.parts
        )
    digest = hashlib.sha256()
    for path in sorted(paths):
        relative = path.relative_to(REPO).as_posix()
        digest.update(relative.encode("utf-8"))
        digest.update(b"\0")
        digest.update(path.read_bytes())
        digest.update(b"\0")
    return digest.hexdigest()


def version_tuple(value: str) -> tuple[int, int, int]:
    if re.fullmatch(r"\d+\.\d+\.\d+", value) is None:
        raise SystemExit(f"release gate: invalid semantic version: {value}")
    return tuple(int(part) for part in value.split("."))  # type: ignore[return-value]


def current_version() -> str:
    project = tomllib.loads((REPO / "pyproject.toml").read_text(encoding="utf-8"))
    version = str(project["project"]["version"])
    version_source = (REPO / "src" / "proof_engine" / "version.py").read_text(
        encoding="utf-8"
    )
    match = re.search(r'^__version__\s*=\s*"([^"]+)"$', version_source, re.MULTILINE)
    if match is None or match.group(1) != version:
        raise SystemExit("release gate: pyproject.toml and version.py disagree")
    return version


def release_gate() -> dict[str, str]:
    baseline = json.loads(BASELINE.read_text(encoding="utf-8"))
    version = current_version()
    readme = (REPO / "README.md").read_text(encoding="utf-8")
    changelog = (REPO / "CHANGELOG.md").read_text(encoding="utf-8")
    if f"Current release: `v{version}`" not in readme:
        raise SystemExit("release gate: README.md has no exact current-release marker")
    if re.search(rf"^## {re.escape(version)} - \d{{4}}-\d{{2}}-\d{{2}}$", changelog, re.MULTILINE) is None:
        raise SystemExit("release gate: CHANGELOG.md has no heading for the package version")
    current = {
        "version": version,
        "code_sha256": code_sha256(),
        "README.md": sha256(REPO / "README.md"),
        "CHANGELOG.md": sha256(REPO / "CHANGELOG.md"),
    }
    if current["code_sha256"] != baseline["code_sha256"]:
        if version_tuple(version) <= version_tuple(str(baseline["version"])):
            raise SystemExit("release gate: code changed without a version increment")
        for document in ("README.md", "CHANGELOG.md"):
            if current[document] == baseline[document]:
                raise SystemExit(
                    f"release gate: code changed but {document} was not updated"
                )
    elif version != baseline["version"]:
        raise SystemExit("release gate: version changed without a code change")
    print(
        "release gate: PASS: "
        f"v{version}, README and CHANGELOG synchronized with the code delta"
    )
    return current


def run(command: list[str]) -> None:
    env = dict(os.environ, PROOF_ENGINE_CONFIG="", PYTHONIOENCODING="utf-8")
    log = REPO / "dist" / "build-validation.log"
    log.parent.mkdir(exist_ok=True)
    with log.open("a", encoding="utf-8") as output:
        completed = subprocess.run(command, cwd=REPO, env=env, stdin=subprocess.DEVNULL,
                                   stdout=output, stderr=subprocess.STDOUT, check=False,
                                   creationflags=subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0)
    if completed.returncode:
        print("\n".join(log.read_text(encoding="utf-8", errors="replace").splitlines()[-35:]))
    if completed.returncode != 0:
        raise SystemExit(completed.returncode)


def build_public_source() -> Path:
    sys.path.insert(0, str(REPO / "src"))
    from proof_engine.distribution import source_files
    files = source_files(REPO)
    entries = {p.relative_to(REPO).as_posix(): p.read_bytes() for p in files}
    manifest = {"schema_version": 1, "version": current_version(), "license": "MIT",
                "files": {name: hashlib.sha256(data).hexdigest() for name, data in sorted(entries.items())}}
    entries["source_manifest.json"] = (json.dumps(manifest, indent=2) + "\n").encode()
    target = REPO / "dist" / f"proof-engine-infrastructure-v{current_version()}-source.zip"
    with zipfile.ZipFile(target, "w", zipfile.ZIP_DEFLATED) as bundle:
        for name, data in sorted(entries.items()):
            item = zipfile.ZipInfo(name, (2026, 1, 1, 0, 0, 0))
            item.compress_type = zipfile.ZIP_DEFLATED
            bundle.writestr(item, data)
    target.with_suffix(".zip.sha256").write_text(f"{sha256(target)}  {target.name}\n", encoding="utf-8")
    print(f"public source: {target}")
    return target


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Fail-closed package build: release surfaces, tests, compile, artifacts."
    )
    parser.add_argument("--gate-only", action="store_true")
    parser.add_argument(
        "--finalize",
        action="store_true",
        help="after a successful build, record this release as the next baseline",
    )
    args = parser.parse_args()
    current = release_gate()
    core_runner = """import sys, unittest
loader = unittest.defaultTestLoader
suites = [loader.loadTestsFromName(name) for name in sys.argv[1:]]
empty = [name for name, suite in zip(sys.argv[1:], suites) if not suite.countTestCases()]
if empty:
    raise SystemExit('release gate: named test suites contain zero tests: ' + ', '.join(empty))
result = unittest.TextTestRunner(verbosity=2).run(unittest.TestSuite(suites))
raise SystemExit(not result.wasSuccessful())
"""
    run([sys.executable, "-c", core_runner, *CORE_TESTS])
    run([sys.executable, "-m", "unittest", "-v", "tests.test_public_distribution"])
    run([sys.executable, "-m", "compileall", "-q", "src", "scripts", "tests"])
    if not args.gate_only:
        run([sys.executable, "-m", "build"])
        run([sys.executable, "-B", "-X", "utf8", "scripts/verify_wheel.py",
             str(REPO / "dist" / f"proof_engine_infrastructure-{current_version()}-py3-none-any.whl")])
        build_public_source()
    if args.finalize:
        BASELINE.write_text(
            json.dumps(current, indent=2, sort_keys=True) + "\n", encoding="utf-8"
        )
        print(f"release baseline finalized: v{current['version']}")
    print("package build: PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
