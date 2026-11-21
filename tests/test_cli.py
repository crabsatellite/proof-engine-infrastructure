from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "src"))

from proof_engine.cli import (
    _apply_lean_metadata_presentation_proposal,
    _materialize_planned_component,
    _semantic_component_exact_alias,
    _structural_lean_errors,
    main,
)
from proof_engine.errors import ValidationError
from proof_engine.definitions import definition_gate_policy
from proof_engine.gates import check_project
from proof_engine.gates import assertion_subject_sha256
from proof_engine.gates import _verify_references
from proof_engine.gates import validate_registered_check_contract
from proof_engine.installer import install_project
from proof_engine.io import atomic_write_json, load_json, sha256_file
from proof_engine.paths import ProjectPaths


def write(path: Path, text: str) -> None:
    path.write_text(text, encoding="utf-8")


class CliTest(unittest.TestCase):
    def test_edge_reopen_invalidates_candidate_positive_evidence(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-reopen-") as raw:
            root = Path(raw)
            install_project(root, project_id="reopen-project")
            paths = ProjectPaths.discover(root)
            graph = load_json(paths.graph)
            edge = graph["edges"][0]
            edge["status"] = "candidate"
            edge["owner"] = None
            edge["candidate_at"] = "2026-08-24T00:00:00+00:00"
            edge["assertion_evidence"] = {"mode": "machine", "check_ids": ["OLD"]}
            edge["evidence"].update(
                {
                    "bindings": ["BIND-OLD"],
                    "checks": ["CHECK-OLD"],
                    "references": ["REF-OLD"],
                    "resources": ["RESOURCE-OLD"],
                }
            )
            atomic_write_json(paths.graph, graph)

            self.assertEqual(
                main(
                    [
                        "--project",
                        str(root),
                        "edge",
                        "reopen",
                        "EDGE-TARGET",
                        "--owner",
                        "reopen-test",
                        "--reason",
                        "candidate proof changed its mathematical object",
                    ]
                ),
                0,
            )
            reopened = load_json(paths.graph)["edges"][0]
            self.assertEqual(reopened["status"], "active")
            self.assertEqual(reopened["owner"], "reopen-test")
            self.assertNotIn("candidate_at", reopened)
            self.assertNotIn("assertion_evidence", reopened)
            for category in ("bindings", "checks", "references", "resources"):
                self.assertEqual(reopened["evidence"][category], [])
            record = reopened["reopen_invalidations"][-1]
            self.assertEqual(
                record["reason"],
                "candidate proof changed its mathematical object",
            )
            self.assertEqual(
                record["previous_assertion_evidence"]["check_ids"], ["OLD"]
            )
            self.assertEqual(
                record["previous_positive_evidence"]["checks"], ["CHECK-OLD"]
            )

    def test_retired_registry_entries_are_not_validatable_or_consumable(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-retired-registry-") as raw:
            root = Path(raw)
            install_project(root, project_id="retired-registry-project")
            paths = ProjectPaths.discover(root)
            checks = load_json(paths.checks)
            checks["checks"].append(
                {
                    "id": "CHECK-RETIRED",
                    "status": "retired",
                    "retirement": {"reason": "the checker proved the wrong object"},
                    "kind": "script",
                    "cwd": ".",
                    "command": ["python", "missing.py"],
                    "inputs": [
                        {
                            "path": "missing.py",
                            "sha256": "0" * 64,
                            "forbidden_tokens": [],
                        }
                    ],
                    "required_exit_code": 0,
                    "required_stdout_regex": None,
                    "timeout_seconds": 1,
                    "assumptions": [],
                }
            )
            atomic_write_json(paths.checks, checks)
            check_project(ProjectPaths.discover(root))
            with self.assertRaisesRegex(ValidationError, "unknown check: CHECK-RETIRED"):
                validate_registered_check_contract(
                    ProjectPaths.discover(root), "CHECK-RETIRED"
                )

    def test_revoked_definition_keeps_seal_without_requiring_false_surface(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-revoked-definition-") as raw:
            root = Path(raw)
            install_project(root, project_id="revoked-definition-project")
            paths = ProjectPaths.discover(root)
            write(root / "surface.md", "The old analytic producer is proved.\n")
            write(root / "check.py", "print('OPEN')\n")
            self.assertEqual(
                main(
                    [
                        "--project",
                        str(root),
                        "checker",
                        "register",
                        "CHECK-OLD-FALSE-PRODUCER",
                        "--edge",
                        "EDGE-TARGET",
                        "--kind",
                        "script",
                        "--input",
                        "check.py",
                        "--command",
                        sys.executable,
                        "check.py",
                    ]
                ),
                0,
            )
            manifest = {
                "schema_version": 2,
                "definitions": [
                    {
                        "id": "DEF-OLD-FALSE-PRODUCER",
                        "symbol": "oldFalseProducer",
                        "namespace": "test.revoked",
                        "kind": "relation",
                        "definition": "The old analytic producer is proved.",
                        "domain": "test objects",
                        "codomain": "false positive output",
                        "quantifier_order": [],
                        "dependencies": [],
                        "aliases": [],
                        "normalization": "exact",
                        "sign": "unchanged",
                        "endpoints": "all test points",
                        "multiplicity": "one",
                        "source_anchors": [
                            {
                                "path": "surface.md",
                                "text": "The old analytic producer is proved.",
                                "locator": "line 1",
                                "occurrence_count": 1,
                            }
                        ],
                        "claim_guard": {
                            "mode": "open-obligation",
                            "proof_status": "open",
                            "nondegeneracy_conditions": [],
                            "degenerate_branches": [],
                            "adversarial_witnesses": [],
                            "verification_check_ids": [
                                "CHECK-OLD-FALSE-PRODUCER"
                            ],
                            "source_reference_ids": [],
                        },
                    }
                ],
                "contracts": [],
            }
            atomic_write_json(root / "definitions-import.json", manifest)
            self.assertEqual(
                main(
                    [
                        "--project",
                        str(root),
                        "definition",
                        "import",
                        "--manifest",
                        "definitions-import.json",
                    ]
                ),
                0,
            )
            config = load_json(paths.config_path)
            config["policy"]["definition_gate_policy"]["revoked_definition_ids"] = [
                "DEF-OLD-FALSE-PRODUCER"
            ]
            atomic_write_json(paths.config_path, config)
            checks = load_json(paths.checks)
            checks["checks"][0]["status"] = "retired"
            checks["checks"][0]["retirement"] = {
                "reason": "the checker supported the revoked false producer"
            }
            atomic_write_json(paths.checks, checks)
            (root / "surface.md").unlink()
            check_project(ProjectPaths.discover(root))

    def test_definition_gate_parses_contract_revocations_fail_closed(self) -> None:
        parsed = definition_gate_policy(
            {
                "definition_gate_policy": {
                    "mode": "enforce",
                    "revoked_contract_ids": ["DEFCON-OLD-CHECK"],
                    "required_edge_statuses": [],
                    "required_route_statuses": [],
                }
            }
        )
        self.assertEqual(parsed["revoked_contract_ids"], ["DEFCON-OLD-CHECK"])

    def test_legacy_machine_scripts_may_verify_references_without_policy(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-reference-compat-") as raw:
            root = Path(raw)
            self.assertEqual(_verify_references(root, {}), {})

    def test_revoked_edges_cannot_reenter_a_positive_lifecycle(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-revoked-edge-") as raw:
            root = Path(raw)
            install_project(root, project_id="revoked-edge-project")
            paths = ProjectPaths.discover(root)
            config = load_json(paths.config_path)
            config["policy"]["definition_gate_policy"].update(
                {
                    "mode": "enforce",
                    "revoked_edge_ids": ["EDGE-TARGET"],
                    "required_edge_statuses": [],
                    "required_route_statuses": [],
                }
            )
            atomic_write_json(paths.config_path, config)
            paths = ProjectPaths.discover(root)

            # A quarantined unclaimed edge remains auditable historical data.
            check_project(paths)
            with self.assertRaisesRegex(
                ValidationError,
                "definition revoked edge lifecycle guard failed: EDGE-TARGET",
            ):
                check_project(paths, prospective_edge="EDGE-TARGET")

            graph = load_json(paths.graph)
            graph["edges"][0]["status"] = "active"
            graph["edges"][0]["owner"] = "revoked-edge-test"
            atomic_write_json(paths.graph, graph)
            with self.assertRaisesRegex(
                ValidationError,
                "definition revoked edge lifecycle guard failed: EDGE-TARGET",
            ):
                check_project(ProjectPaths.discover(root))

    def test_machine_assertion_refresh_rejects_earned_edge(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-assertion-refresh-") as raw:
            root = Path(raw)
            install_project(root, project_id="assertion-refresh-project")
            paths = ProjectPaths.discover(root)
            prefix = ["--project", str(root)]
            write(root / "statement.md", "Exact conclusion.\n")
            write(root / "check.py", "print('OK')\n")
            graph = load_json(paths.graph)
            edge = graph["edges"][0]
            subject_fields = (
                "id",
                "title",
                "inputs",
                "output",
                "acceptance",
                "semantic_profile",
                "taint",
                "assertion_evidence",
            )
            subject_sha = assertion_subject_sha256(
                {key: edge[key] for key in subject_fields if key in edge}
            )

            def write_binding() -> None:
                atomic_write_json(
                    root / "binding.json",
                    {
                        "schema_version": 1,
                        "subject_sha256": subject_sha,
                        "statement": {
                            "path": "statement.md",
                            "sha256": sha256_file(root / "statement.md"),
                        },
                        "check_ids": ["CHECK-ASSERTION-REFRESH"],
                        "reference_ids": [],
                        "type_contract": {
                            "object": "the exact synthetic edge",
                            "scope": "the complete synthetic statement",
                            "normalization": "identity",
                            "quantifiers": "all synthetic inputs",
                            "conclusion": "Exact conclusion.",
                        },
                    },
                )

            write_binding()
            self.assertEqual(
                main(
                    [
                        *prefix,
                        "checker",
                        "register",
                        "CHECK-ASSERTION-REFRESH",
                        "--edge",
                        "EDGE-TARGET",
                        "--kind",
                        "script",
                        "--input",
                        "statement.md",
                        "--input",
                        "binding.json",
                        "--input",
                        "check.py",
                        "--command",
                        sys.executable,
                        "check.py",
                    ]
                ),
                0,
            )
            assertion_args = [
                *prefix,
                "edge",
                "assertion-machine",
                "EDGE-TARGET",
                "--statement",
                "statement.md",
                "--binding-manifest",
                "binding.json",
                "--check",
                "CHECK-ASSERTION-REFRESH",
            ]
            self.assertEqual(main(assertion_args), 0)
            graph = load_json(paths.graph)
            graph["edges"][0]["status"] = "earned"
            atomic_write_json(paths.graph, graph)

            write(root / "statement.md", "Exact conclusion.\nReviewed wording.\n")
            write_binding()
            self.assertEqual(
                main(
                    [
                        *prefix,
                        "checker",
                        "refresh",
                        "CHECK-ASSERTION-REFRESH",
                    ]
                ),
                0,
            )
            original_assertion = load_json(paths.graph)["edges"][0][
                "assertion_evidence"
            ]
            self.assertEqual(main([*assertion_args, "--refresh"]), 2)
            refreshed = load_json(paths.graph)["edges"][0]["assertion_evidence"]
            self.assertEqual(
                refreshed["statement"]["sha256"],
                original_assertion["statement"]["sha256"],
            )

    def test_checker_refresh_repins_analytic_object_contract_pointer(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-contract-refresh-") as raw:
            root = Path(raw)
            install_project(root, project_id="contract-refresh-project")
            paths = ProjectPaths.discover(root)
            write(root / "check.py", "print('OK')\n")
            write(root / "contract.json", "{}\n")
            prefix = ["--project", str(root)]
            self.assertEqual(
                main(
                    [
                        *prefix,
                        "checker",
                        "register",
                        "CHECK-CONTRACT-REFRESH",
                        "--edge",
                        "EDGE-TARGET",
                        "--kind",
                        "script",
                        "--input",
                        "check.py",
                        "--input",
                        "contract.json",
                        "--command",
                        "python",
                        "check.py",
                    ]
                ),
                0,
            )
            self.assertEqual(
                main(
                    [
                        *prefix,
                        "checker",
                        "set-analytic-object-contract",
                        "CHECK-CONTRACT-REFRESH",
                        "--manifest",
                        "contract.json",
                    ]
                ),
                0,
            )
            write(root / "contract.json", '{"schema_version": 1}\n')
            new_digest = sha256_file(root / "contract.json")
            self.assertEqual(
                main(
                    [
                        *prefix,
                        "checker",
                        "refresh",
                        "CHECK-CONTRACT-REFRESH",
                    ]
                ),
                0,
            )
            refreshed = load_json(paths.checks)["checks"][0]
            self.assertEqual(
                refreshed["analytic_object_contract"]["sha256"], new_digest
            )
            contract_input = next(
                row for row in refreshed["inputs"] if row["path"] == "contract.json"
            )
            self.assertEqual(contract_input["sha256"], new_digest)

    def test_checker_analytic_outputs_require_registered_immutable_definitions(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-analytic-outputs-") as raw:
            root = Path(raw)
            install_project(root, project_id="analytic-output-project")
            paths = ProjectPaths.discover(root)
            write(root / "check.py", "print('OK')\n")
            prefix = ["--project", str(root)]
            self.assertEqual(
                main(
                    [
                        *prefix,
                        "checker",
                        "register",
                        "CHECK-ANALYTIC",
                        "--edge",
                        "EDGE-TARGET",
                        "--kind",
                        "script",
                        "--input",
                        "check.py",
                        "--command",
                        "python",
                        "check.py",
                    ]
                ),
                0,
            )
            definitions = load_json(paths.definitions)
            definitions["definitions"].append({"id": "DEF-OUTPUT"})
            atomic_write_json(paths.definitions, definitions)
            self.assertEqual(
                main(
                    [
                        *prefix,
                        "checker",
                        "set-analytic-outputs",
                        "CHECK-ANALYTIC",
                        "--definition-id",
                        "DEF-OUTPUT",
                    ]
                ),
                0,
            )
            checks = load_json(paths.checks)
            check = next(
                row for row in checks["checks"] if row["id"] == "CHECK-ANALYTIC"
            )
            self.assertEqual(
                check["analytic_output_definition_ids"], ["DEF-OUTPUT"]
            )
            self.assertEqual(
                check["analytic_output_evidence_scope"], "support-only"
            )
            self.assertEqual(
                main(
                    [
                        *prefix,
                        "checker",
                        "set-analytic-outputs",
                        "CHECK-ANALYTIC",
                        "--definition-id",
                        "DEF-OUTPUT",
                        "--evidence-scope",
                        "full-producer",
                    ]
                ),
                0,
            )
            checks = load_json(paths.checks)
            check = next(
                row for row in checks["checks"] if row["id"] == "CHECK-ANALYTIC"
            )
            self.assertEqual(
                check["analytic_output_evidence_scope"], "full-producer"
            )
            self.assertEqual(
                main(
                    [
                        *prefix,
                        "checker",
                        "set-analytic-outputs",
                        "CHECK-ANALYTIC",
                        "--definition-id",
                        "DEF-UNKNOWN",
                    ]
                ),
                2,
            )

    def test_legacy_draft_build_materializes_importable_exact_modules(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-draft-build-") as raw:
            root = Path(raw)
            install_project(root, project_id="draft-build-project")
            lean_root = root / "formal" / "machine"
            lean_root.mkdir(parents=True)
            external_root = root / ("long-source-segment-" * 10)
            external_root.mkdir()
            write(
                external_root / "ExactModule.lean",
                "theorem exactModule : True := trivial\n",
            )
            write(
                lean_root / "ImportsExact.lean",
                "import ExactModule\ntheorem importsExact : True := exactModule\n",
            )
            atomic_write_json(
                root / ".proof-engine" / "lean.json",
                {"schema_version": 1, "lean_root": "formal/machine"},
            )
            output_root = (lean_root / ".lake" / "build" / "lib" / "lean").resolve()
            sysroot = root / "toolchain"
            lean = sysroot / "bin" / "lean.exe"
            lean.parent.mkdir(parents=True)
            lean.write_bytes(b"synthetic lean")
            probe = subprocess.CompletedProcess(
                args=[],
                returncode=0,
                stdout=json.dumps(
                    {
                        "LEAN": str(lean),
                        "LEAN_PATH": str(output_root),
                        "LEAN_SRC_PATH": str(lean_root),
                        "LEAN_SYSROOT": str(sysroot),
                        "PATH": str(lean.parent),
                    }
                ),
                stderr="",
            )
            listed = subprocess.CompletedProcess(
                args=[],
                returncode=0,
                stdout=(
                    "formal/machine/ImportsExact.lean\n"
                    f"{external_root.relative_to(root).as_posix()}/ExactModule.lean\n"
                ),
                stderr="",
            )
            compiled = subprocess.CompletedProcess(args=[], returncode=0)
            with (
                patch("proof_engine.cli.shutil.which", return_value="C:/lean/lake.exe"),
                patch("proof_engine.cli.subprocess.run") as run,
            ):
                run.side_effect = [probe, listed, compiled, compiled]
                self.assertEqual(
                    main(
                        [
                            "--project",
                            str(root),
                            "lean",
                            "draft-build",
                            "--module",
                            "ImportsExact",
                            "--memory",
                            "16384",
                        ]
                    ),
                    0,
                )
            commands = [call.args[0] for call in run.call_args_list[2:]]
            self.assertEqual(
                commands[0],
                [
                    str(lean.resolve()),
                    "--trust=0",
                    "-DwarningAsError=true",
                    "-M",
                    "16384",
                    "-q",
                    "-R",
                    (
                        "\\\\?\\" + str(external_root.resolve())
                        if os.name == "nt"
                        and len(str((external_root / "ExactModule.lean").resolve()))
                        >= 260
                        else str(external_root.resolve())
                    ),
                    "-o",
                    str(output_root / "ExactModule.olean"),
                    (
                        "\\\\?\\"
                        + str((external_root / "ExactModule.lean").resolve())
                        if os.name == "nt"
                        and len(str((external_root / "ExactModule.lean").resolve()))
                        >= 260
                        else "ExactModule.lean"
                    ),
                ],
            )
            self.assertEqual(
                commands[1][-5:],
                [
                    "-R",
                    str(lean_root.resolve()),
                    "-o",
                    str(output_root / "ImportsExact.olean"),
                    "ImportsExact.lean",
                ],
            )
            self.assertTrue(
                run.call_args_list[-2].kwargs["cwd"].samefile(external_root)
            )
            self.assertTrue(
                run.call_args_list[-1].kwargs["cwd"].samefile(lean_root)
            )
            self.assertEqual(
                run.call_args_list[-1].kwargs["env"]["PROOF_ENGINE_ENTITY_BUILD"],
                "1",
            )

    def test_legacy_draft_build_rebuilds_stale_local_import_before_target(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-draft-stale-") as raw:
            root = Path(raw)
            install_project(root, project_id="draft-stale-project")
            lean_root = root / "formal" / "machine"
            lean_root.mkdir(parents=True)
            external_root = root / "external"
            external_root.mkdir()
            dependency = external_root / "ExactModule.lean"
            target = lean_root / "ImportsExact.lean"
            write(dependency, "theorem exactModule : True := trivial\n")
            write(
                target,
                "import ExactModule\ntheorem importsExact : True := exactModule\n",
            )
            atomic_write_json(
                root / ".proof-engine" / "lean.json",
                {"schema_version": 1, "lean_root": "formal/machine"},
            )
            output_root = (lean_root / ".lake" / "build" / "lib" / "lean").resolve()
            output_root.mkdir(parents=True)
            dependency_output = output_root / "ExactModule.olean"
            target_output = output_root / "ImportsExact.olean"
            dependency_output.write_bytes(b"stale dependency")
            target_output.write_bytes(b"stale target")
            old_ns = 1_600_000_000_000_000_000
            os.utime(dependency_output, ns=(old_ns, old_ns))
            os.utime(target_output, ns=(old_ns, old_ns))
            new_ns = old_ns + 10_000_000_000
            os.utime(dependency, ns=(new_ns, new_ns))
            os.utime(target, ns=(new_ns, new_ns))
            sysroot = root / "toolchain"
            lean = sysroot / "bin" / "lean.exe"
            lean.parent.mkdir(parents=True)
            lean.write_bytes(b"synthetic lean")
            probe = subprocess.CompletedProcess(
                args=[],
                returncode=0,
                stdout=json.dumps(
                    {
                        "LEAN": str(lean),
                        "LEAN_PATH": str(output_root),
                        "LEAN_SRC_PATH": str(lean_root),
                        "LEAN_SYSROOT": str(sysroot),
                        "PATH": str(lean.parent),
                    }
                ),
                stderr="",
            )
            listed = subprocess.CompletedProcess(
                args=[],
                returncode=0,
                stdout=(
                    "formal/machine/ImportsExact.lean\n"
                    "external/ExactModule.lean\n"
                ),
                stderr="",
            )
            compiled = subprocess.CompletedProcess(args=[], returncode=0)
            with (
                patch("proof_engine.cli.shutil.which", return_value="C:/lean/lake.exe"),
                patch("proof_engine.cli.subprocess.run") as run,
            ):
                run.side_effect = [probe, listed, compiled, compiled]
                self.assertEqual(
                    main(
                        [
                            "--project",
                            str(root),
                            "lean",
                            "draft-build",
                            "--module",
                            "ImportsExact",
                            "--memory",
                            "16384",
                        ]
                    ),
                    0,
                )
            compiled_commands = [call.args[0] for call in run.call_args_list[2:]]
            self.assertEqual(len(compiled_commands), 2)
            self.assertIn("ExactModule.lean", compiled_commands[0][-1])
            self.assertIn("ImportsExact.lean", compiled_commands[1][-1])

    def test_legacy_draft_build_fails_closed_on_zero_exit_error_diagnostic(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-draft-error-") as raw:
            root = Path(raw)
            install_project(root, project_id="draft-error-project")
            lean_root = root / "formal" / "machine"
            lean_root.mkdir(parents=True)
            write(lean_root / "Broken.lean", "theorem broken : True := by exact False.elim (by trivial)\n")
            atomic_write_json(
                root / ".proof-engine" / "lean.json",
                {"schema_version": 1, "lean_root": "formal/machine"},
            )
            output_root = (lean_root / ".lake" / "build" / "lib" / "lean").resolve()
            sysroot = root / "toolchain"
            lean = sysroot / "bin" / "lean.exe"
            lean.parent.mkdir(parents=True)
            lean.write_bytes(b"synthetic lean")
            probe = subprocess.CompletedProcess(
                args=[],
                returncode=0,
                stdout=json.dumps(
                    {
                        "LEAN": str(lean),
                        "LEAN_PATH": str(output_root),
                        "LEAN_SRC_PATH": str(lean_root),
                        "LEAN_SYSROOT": str(sysroot),
                        "PATH": str(lean.parent),
                    }
                ),
                stderr="",
            )
            compiled_with_error = subprocess.CompletedProcess(
                args=[],
                returncode=0,
                stdout="Broken.lean:1:1: error(lean.typeMismatch): synthetic failure\n",
                stderr="",
            )
            with (
                patch("proof_engine.cli.shutil.which", return_value="C:/lean/lake.exe"),
                patch("proof_engine.cli.subprocess.run") as run,
            ):
                run.side_effect = [probe, compiled_with_error]
                self.assertNotEqual(
                    main(
                        [
                            "--project",
                            str(root),
                            "lean",
                            "draft-build",
                            "--module",
                            "Broken",
                        ]
                    ),
                    0,
                )

    def test_immutable_definition_gate_is_complete_and_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-definitions-") as raw:
            root = Path(raw)
            install_project(root, project_id="definition-gate-project")
            config = load_json(root / ".proof-engine" / "config.json")
            config["policy"]["definition_gate_policy"]["mode"] = "enforce"
            config["policy"]["definition_gate_policy"]["required_edge_statuses"] = [
                "active", "candidate", "earned"
            ]
            atomic_write_json(root / ".proof-engine" / "config.json", config)
            prefix = ["--project", str(root)]
            self.assertEqual(
                main([*prefix, "edge", "activate", "EDGE-TARGET", "--owner", "agent"]),
                0,
            )
            paths = ProjectPaths.discover(root)
            with self.assertRaisesRegex(
                ValidationError, "definition gate has ungated consumers"
            ):
                check_project(paths)

            write(
                root / "paper.md",
                "Let X be the common positive scale.\n"
                "The input inventory consists exactly of X.\n"
                "Every positive target route must retain the semantic guard.\n",
            )
            manifest = {
                "schema_version": 1,
                "definitions": [
                    {
                        "id": "DEF-INPUTS",
                        "symbol": "INPUTS",
                        "namespace": "target",
                        "kind": "input-inventory",
                        "definition": "The complete input surface consists exactly of X.",
                        "domain": "definition ids",
                        "codomain": "complete dependency closure",
                        "quantifier_order": [],
                        "dependencies": ["DEF-X"],
                        "aliases": [],
                        "normalization": "not-applicable",
                        "sign": "not-applicable",
                        "endpoints": "not-applicable",
                        "multiplicity": "each definition occurs once",
                        "source_anchors": [
                            {
                                "path": "paper.md",
                                "text": "The input inventory consists exactly of X.",
                                "locator": "line 2",
                                "occurrence_count": 1,
                            }
                        ],
                    },
                    {
                        "id": "DEF-X",
                        "symbol": "X",
                        "namespace": "target",
                        "kind": "parameter",
                        "definition": "The common positive scale.",
                        "domain": "positive real numbers",
                        "codomain": "real numbers",
                        "quantifier_order": ["fix X before every dependent object"],
                        "dependencies": [],
                        "aliases": [],
                        "normalization": "one common scale",
                        "sign": "positive",
                        "endpoints": "X>1",
                        "multiplicity": "one common X",
                        "source_anchors": [
                            {
                                "path": "paper.md",
                                "text": "Let X be the common positive scale.",
                                "locator": "line 1",
                                "occurrence_count": 1,
                            }
                        ],
                    },
                    {
                        "id": "DEF-Z-SEMANTIC-GUARD",
                        "symbol": "semanticGuard",
                        "namespace": "target",
                        "kind": "relation",
                        "definition": "The immutable target-route semantic guard.",
                        "domain": "positive target routes",
                        "codomain": "object-faithful routes",
                        "quantifier_order": ["bind the guard before positive credit"],
                        "dependencies": [],
                        "aliases": [],
                        "normalization": "exact",
                        "sign": "not-applicable",
                        "endpoints": "all positive route states",
                        "multiplicity": "one guard per route",
                        "source_anchors": [
                            {
                                "path": "paper.md",
                                "text": "Every positive target route must retain the semantic guard.",
                                "locator": "line 3",
                                "occurrence_count": 1,
                            }
                        ],
                    },
                ],
                "contracts": [
                    {
                        "id": "DEFCON-EDGE-TARGET",
                        "consumer_type": "edge",
                        "consumer_id": "EDGE-TARGET",
                        "inventory_definition_id": "DEF-INPUTS",
                        "usages": [
                            {
                                "definition_id": "DEF-INPUTS",
                                "role": "complete input inventory",
                                "transport": "identical",
                                "note": "No undeclared input is permitted.",
                            },
                            {
                                "definition_id": "DEF-X",
                                "role": "common scale",
                                "transport": "identical",
                                "note": "The edge consumes the same X.",
                            },
                        ],
                    }
                ],
            }
            atomic_write_json(root / "definitions-import.json", manifest)
            self.assertEqual(
                main(
                    [
                        *prefix,
                        "definition",
                        "import",
                        "--manifest",
                        "definitions-import.json",
                    ]
                ),
                0,
            )
            report = check_project(paths)
            self.assertTrue(
                any(note.startswith("definition gate passed:") for note in report.notes)
            )
            self.assertEqual(
                main(
                    [
                        *prefix,
                        "definition",
                        "import",
                        "--manifest",
                        "definitions-import.json",
                    ]
                ),
                2,
            )

            write(root / "route.md", "A new exact route on the same input surface.\n")
            self.assertEqual(
                main(
                    [
                        *prefix,
                        "route",
                        "register",
                        "ROUTE-NEW",
                        "--edge",
                        "EDGE-TARGET",
                        "--status",
                        "candidate",
                        "--object",
                        "the exact target object",
                        "--transform",
                        "consume the same X",
                        "--interface",
                        "the same target interface",
                        "--failure",
                        "not yet analytically closed",
                        "--evidence",
                        "route.md",
                    ]
                ),
                0,
            )
            config = load_json(paths.config_path)
            config["policy"]["definition_gate_policy"].update(
                {
                    "required_route_statuses": [],
                    "required_route_edge_ids": ["EDGE-TARGET"],
                }
            )
            atomic_write_json(paths.config_path, config)
            paths = ProjectPaths.discover(root)
            with self.assertRaisesRegex(
                ValidationError, "definition gate has ungated consumers: route:ROUTE-NEW"
            ):
                check_project(paths)
            route_contract = {
                "schema_version": 1,
                "definitions": [],
                "contracts": [
                    {
                        "id": "DEFCON-ROUTE-NEW",
                        "consumer_type": "route",
                        "consumer_id": "ROUTE-NEW",
                        "inventory_definition_id": "DEF-INPUTS",
                        "usages": manifest["contracts"][0]["usages"],
                    }
                ],
            }
            atomic_write_json(root / "route-definitions-import.json", route_contract)
            self.assertEqual(
                main(
                    [
                        *prefix,
                        "definition",
                        "import",
                        "--manifest",
                        "route-definitions-import.json",
                    ]
                ),
                0,
            )
            check_project(paths)

            config = load_json(paths.config_path)
            config["policy"]["definition_gate_policy"]["route_dependency_guards"] = [
                {
                    "id": "GUARD-TARGET-SEMANTICS",
                    "edge_ids": ["EDGE-TARGET"],
                    "route_statuses": ["candidate"],
                    "required_definition_ids": ["DEF-Z-SEMANTIC-GUARD"],
                    "forbidden_definition_ids": [],
                    "when_any_definition_ids": ["DEF-X"],
                }
            ]
            atomic_write_json(paths.config_path, config)
            paths = ProjectPaths.discover(root)
            with self.assertRaisesRegex(
                ValidationError,
                "definition route dependency guard failed: "
                "GUARD-TARGET-SEMANTICS:ROUTE-NEW missing DEF-Z-SEMANTIC-GUARD",
            ):
                check_project(paths)

            config["policy"]["definition_gate_policy"]["route_dependency_guards"][0][
                "required_definition_ids"
            ] = ["DEF-X"]
            atomic_write_json(paths.config_path, config)
            paths = ProjectPaths.discover(root)
            check_project(paths)

            config["policy"]["definition_gate_policy"]["route_dependency_guards"][0][
                "forbidden_definition_ids"
            ] = ["DEF-X"]
            atomic_write_json(paths.config_path, config)
            paths = ProjectPaths.discover(root)
            with self.assertRaisesRegex(
                ValidationError,
                "definition route dependency guard failed: "
                "GUARD-TARGET-SEMANTICS:ROUTE-NEW contains forbidden DEF-X",
            ):
                check_project(paths)
            config["policy"]["definition_gate_policy"]["route_dependency_guards"][0][
                "forbidden_definition_ids"
            ] = []

            config["policy"]["definition_gate_policy"][
                "revoked_definition_ids"
            ] = ["DEF-X"]
            atomic_write_json(paths.config_path, config)
            paths = ProjectPaths.discover(root)
            with self.assertRaisesRegex(
                ValidationError,
                "REVOKED-DEFINITIONS:ROUTE-NEW contains revoked DEF-X",
            ):
                check_project(paths)
            config["policy"]["definition_gate_policy"][
                "revoked_definition_ids"
            ] = []

            # A conditional dependency guard is inert when none of its trigger
            # definitions are consumed by the route.  This permits disjoint
            # proof architectures on one target edge without weakening the
            # correction chain for routes that actually enter it.
            conditional = config["policy"]["definition_gate_policy"][
                "route_dependency_guards"
            ][0]
            conditional["required_definition_ids"] = ["DEF-Z-SEMANTIC-GUARD"]
            conditional["when_any_definition_ids"] = ["DEF-Z-SEMANTIC-GUARD"]
            atomic_write_json(paths.config_path, config)
            paths = ProjectPaths.discover(root)
            check_project(paths)

            write(root / "paper.md", "Let Y be a changed scale.\n")
            with self.assertRaisesRegex(ValidationError, "anchor 0 count is 0"):
                check_project(paths)

            write(
                root / "paper.md",
                "Let X be the common positive scale.\n"
                "The input inventory consists exactly of X.\n",
            )
            payload = load_json(paths.definitions)
            payload["definitions"][1]["domain"] = "integers"
            atomic_write_json(paths.definitions, payload)
            with self.assertRaisesRegex(ValidationError, "immutable identity drift"):
                check_project(paths)

    def test_v2_claim_guards_block_hidden_division_and_open_output_promotion(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-claim-guards-") as raw:
            root = Path(raw)
            install_project(root, project_id="claim-guard-project")
            paths = ProjectPaths.discover(root)
            prefix = ["--project", str(root)]
            write(root / "source.md", "Source implication direction.\n")
            write(
                root / "paper.md",
                "Guarded equivalence on A nonzero.\nWeighted trace remains open.\n",
            )
            write(root / "check.py", "print('CLAIM-GUARD-PASS')\n")
            self.assertEqual(
                main(
                    [
                        *prefix,
                        "reference",
                        "pin",
                        "REF-SOURCE",
                        "--edge",
                        "EDGE-TARGET",
                        "--path",
                        "source.md",
                        "--kind",
                        "literature-primary",
                        "--locator",
                        "source direction",
                        "--anchor",
                        "Source implication direction.",
                    ]
                ),
                0,
            )
            self.assertEqual(
                main(
                    [
                        *prefix,
                        "checker",
                        "register",
                        "CHECK-CLAIM-GUARD",
                        "--edge",
                        "EDGE-TARGET",
                        "--kind",
                        "script",
                        "--input",
                        "check.py",
                        "--input",
                        "paper.md",
                        "--input",
                        "source.md",
                        "--required-stdout-regex",
                        "CLAIM-GUARD-PASS",
                        "--command",
                        sys.executable,
                        "check.py",
                    ]
                ),
                0,
            )

            guarded = {
                "id": "DEF-GUARDED",
                "symbol": "guardedRelation",
                "namespace": "target",
                "kind": "relation",
                "definition": "The two systems are equivalent when A is nonzero.",
                "domain": "integer tuples with a branch guard",
                "codomain": "guarded polynomial systems",
                "quantifier_order": ["split A=0 before dividing by A"],
                "dependencies": [],
                "aliases": [],
                "normalization": "exact",
                "sign": "guarded equivalence",
                "endpoints": "A nonzero",
                "multiplicity": "all tuples retained",
                "source_anchors": [
                    {
                        "path": "paper.md",
                        "text": "Guarded equivalence on A nonzero.",
                        "locator": "line 1",
                        "occurrence_count": 1,
                    }
                ],
                "claim_guard": {
                    "mode": "guarded-equivalence",
                    "proof_status": "proved",
                    "nondegeneracy_conditions": ["A != 0"],
                    "degenerate_branches": ["A = 0"],
                    "adversarial_witnesses": ["A=0 satisfies the reduced system but not the original"],
                    "verification_check_ids": ["CHECK-CLAIM-GUARD"],
                    "source_reference_ids": ["REF-SOURCE"],
                },
            }
            open_obligation = {
                "id": "DEF-OPEN",
                "symbol": "weightedTraceOpen",
                "namespace": "target",
                "kind": "relation",
                "definition": "The coefficient-faithful weighted trace remains open.",
                "domain": "weighted trace",
                "codomain": "fixed-power saving",
                "quantifier_order": ["bind coefficients before exponent arithmetic"],
                "dependencies": ["DEF-GUARDED"],
                "aliases": [],
                "normalization": "squared trace",
                "sign": "open",
                "endpoints": "hard cell",
                "multiplicity": "all levels retained",
                "source_anchors": [
                    {
                        "path": "paper.md",
                        "text": "Weighted trace remains open.",
                        "locator": "line 2",
                        "occurrence_count": 1,
                    }
                ],
                "claim_guard": {
                    "mode": "open-obligation",
                    "proof_status": "open",
                    "nondegeneracy_conditions": [],
                    "degenerate_branches": [],
                    "adversarial_witnesses": [],
                    "verification_check_ids": ["CHECK-CLAIM-GUARD"],
                    "source_reference_ids": [],
                },
            }

            invalid_guarded = json.loads(json.dumps(guarded))
            invalid_guarded["claim_guard"]["degenerate_branches"] = []
            atomic_write_json(
                root / "invalid-v2.json",
                {
                    "schema_version": 2,
                    "definitions": [invalid_guarded, open_obligation],
                    "contracts": [],
                },
            )
            self.assertEqual(
                main(
                    [
                        *prefix,
                        "definition",
                        "import",
                        "--manifest",
                        "invalid-v2.json",
                    ]
                ),
                2,
            )

            atomic_write_json(
                root / "valid-v2.json",
                {
                    "schema_version": 2,
                    "definitions": [guarded, open_obligation],
                    "contracts": [],
                },
            )
            self.assertEqual(
                main(
                    [
                        *prefix,
                        "definition",
                        "import",
                        "--manifest",
                        "valid-v2.json",
                    ]
                ),
                0,
            )
            with self.assertRaisesRegex(
                ValidationError, "proved definition DEF-GUARDED is not an analytic output"
            ):
                check_project(paths)
            self.assertEqual(
                main(
                    [
                        *prefix,
                        "checker",
                        "set-analytic-outputs",
                        "CHECK-CLAIM-GUARD",
                        "--definition-id",
                        "DEF-GUARDED",
                    ]
                ),
                0,
            )
            report = check_project(paths, run_checks=True)
            self.assertEqual(
                [receipt.check_id for receipt in report.checks_run],
                ["CHECK-CLAIM-GUARD"],
            )
            self.assertEqual(
                main(
                    [
                        *prefix,
                        "checker",
                        "set-analytic-outputs",
                        "CHECK-CLAIM-GUARD",
                        "--definition-id",
                        "DEF-GUARDED",
                        "--definition-id",
                        "DEF-OPEN",
                    ]
                ),
                0,
            )
            with self.assertRaisesRegex(
                ValidationError, "open definition DEF-OPEN is falsely declared"
            ):
                check_project(paths)

    def test_v2_inventory_forbidden_dependencies_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-forbidden-deps-") as raw:
            root = Path(raw)
            install_project(root, project_id="forbidden-dependency-project")
            paths = ProjectPaths.discover(root)
            prefix = ["--project", str(root)]
            write(
                root / "paper.md",
                "Historical endpoint constant.\n"
                "Live scale definition.\n"
                "Clean live inventory.\n"
                "Inventory that claims an absent required dependency.\n"
                "Dirty live inventory.\n",
            )
            write(root / "check.py", "print('FORBIDDEN-DEPS-PASS')\n")
            self.assertEqual(
                main(
                    [
                        *prefix,
                        "checker",
                        "register",
                        "CHECK-FORBIDDEN-DEPS",
                        "--edge",
                        "EDGE-TARGET",
                        "--kind",
                        "script",
                        "--input",
                        "check.py",
                        "--input",
                        "paper.md",
                        "--required-stdout-regex",
                        "FORBIDDEN-DEPS-PASS",
                        "--command",
                        sys.executable,
                        "check.py",
                    ]
                ),
                0,
            )

            def definition(
                definition_id: str,
                symbol: str,
                kind: str,
                text: str,
                dependencies: list[str],
            ) -> dict[str, object]:
                return {
                    "id": definition_id,
                    "symbol": symbol,
                    "namespace": "target",
                    "kind": kind,
                    "definition": text,
                    "domain": "exact test objects",
                    "codomain": "exact test objects",
                    "quantifier_order": [],
                    "dependencies": dependencies,
                    "aliases": [],
                    "normalization": "exact",
                    "sign": "not applicable",
                    "endpoints": "exact",
                    "multiplicity": "one",
                    "source_anchors": [
                        {
                            "path": "paper.md",
                            "text": text,
                            "locator": text,
                            "occurrence_count": 1,
                        }
                    ],
                }

            historical = definition(
                "DEF-HISTORICAL-THRESHOLD",
                "oldThreshold",
                "constant",
                "Historical endpoint constant.",
                [],
            )
            live = definition(
                "DEF-LIVE-SCALE",
                "X",
                "parameter",
                "Live scale definition.",
                [],
            )
            atomic_write_json(
                root / "base-definitions.json",
                {
                    "schema_version": 1,
                    "definitions": [historical, live],
                    "contracts": [],
                },
            )
            self.assertEqual(
                main(
                    [
                        *prefix,
                        "definition",
                        "import",
                        "--manifest",
                        "base-definitions.json",
                    ]
                ),
                0,
            )

            clean = definition(
                "DEF-INV-CLEAN",
                "INPUTS_CLEAN",
                "input-inventory",
                "Clean live inventory.",
                ["DEF-LIVE-SCALE"],
            )
            clean["claim_guard"] = {
                "mode": "inventory",
                "proof_status": "open",
                "nondegeneracy_conditions": [],
                "degenerate_branches": [],
                "adversarial_witnesses": [],
                "verification_check_ids": ["CHECK-FORBIDDEN-DEPS"],
                "source_reference_ids": [],
                "forbidden_dependency_ids": ["DEF-HISTORICAL-THRESHOLD"],
                "required_dependency_ids": ["DEF-LIVE-SCALE"],
            }
            atomic_write_json(
                root / "clean-inventory.json",
                {"schema_version": 2, "definitions": [clean], "contracts": []},
            )
            self.assertEqual(
                main(
                    [
                        *prefix,
                        "definition",
                        "import",
                        "--manifest",
                        "clean-inventory.json",
                    ]
                ),
                0,
            )
            check_project(paths)

            missing_required = definition(
                "DEF-INV-MISSING-REQUIRED",
                "INPUTS_MISSING_REQUIRED",
                "input-inventory",
                "Inventory that claims an absent required dependency.",
                ["DEF-LIVE-SCALE"],
            )
            missing_required["claim_guard"] = {
                **clean["claim_guard"],
                "forbidden_dependency_ids": [],
                "required_dependency_ids": ["DEF-HISTORICAL-THRESHOLD"],
            }
            atomic_write_json(
                root / "missing-required-inventory.json",
                {
                    "schema_version": 2,
                    "definitions": [missing_required],
                    "contracts": [],
                },
            )
            self.assertEqual(
                main(
                    [
                        *prefix,
                        "definition",
                        "import",
                        "--manifest",
                        "missing-required-inventory.json",
                    ]
                ),
                2,
            )
            check_project(paths)

            dirty = definition(
                "DEF-INV-DIRTY",
                "INPUTS_DIRTY",
                "input-inventory",
                "Dirty live inventory.",
                ["DEF-HISTORICAL-THRESHOLD", "DEF-LIVE-SCALE"],
            )
            dirty["claim_guard"] = {
                **clean["claim_guard"],
                "verification_check_ids": ["CHECK-FORBIDDEN-DEPS"],
            }
            atomic_write_json(
                root / "dirty-inventory.json",
                {"schema_version": 2, "definitions": [dirty], "contracts": []},
            )
            self.assertEqual(
                main(
                    [
                        *prefix,
                        "definition",
                        "import",
                        "--manifest",
                        "dirty-inventory.json",
                    ]
                ),
                2,
            )
            check_project(paths)

    def test_metadata_presentation_apply_changes_only_declared_container(self) -> None:
        manifest = {
            "dependencies": [{"entity_id": "ENT-B"}, {"entity_id": "ENT-A"}],
            "mathematical_definition": {
                "semantic_profile": {
                    "component_ids": {"object": ["SEM-B", "SEM-A", "SEM-A"]}
                }
            },
            "proof_contract": {
                "recipe": [{"output_component_ids": ["SEM-Z", "SEM-Y", "SEM-Y"]}]
            },
        }
        _apply_lean_metadata_presentation_proposal(
            manifest,
            {"kind": "dependency-order", "proposed": ["ENT-A", "ENT-B"]},
        )
        _apply_lean_metadata_presentation_proposal(
            manifest,
            {
                "kind": "semantic-component-order",
                "field": "mathematical_definition.semantic_profile.component_ids.object",
                "proposed": ["SEM-A", "SEM-B"],
            },
        )
        _apply_lean_metadata_presentation_proposal(
            manifest,
            {
                "kind": "recipe-output-order",
                "field": "proof_contract.recipe[0].output_component_ids",
                "proposed": ["SEM-Y", "SEM-Z"],
            },
        )
        self.assertEqual(
            [row["entity_id"] for row in manifest["dependencies"]],
            ["ENT-A", "ENT-B"],
        )
        self.assertEqual(
            manifest["mathematical_definition"]["semantic_profile"]["component_ids"]["object"],
            ["SEM-A", "SEM-B"],
        )
        self.assertEqual(
            manifest["proof_contract"]["recipe"][0]["output_component_ids"],
            ["SEM-Y", "SEM-Z"],
        )

    def test_component_alias_detection_crosses_output_to_parser_evidence(self) -> None:
        canonical = {
            "id": "SEM-CANONICAL",
            "evidence_kind": "lean-definition",
            "declaration": "Demo.ownerForestProduct",
            "definition": "The exact ordered owner forest product.",
            "roles": ["normalization", "object"],
            "reference_id": "REF-PAPER",
            "producer_entity_id": "ENT-PRODUCER",
        }
        duplicate = {
            "id": "SEM-DUPLICATE",
            "evidence_kind": "gate-output-definition",
            "planned_declaration": "Demo.ownerForestProduct",
            "definition": "The exact ordered owner forest product.",
            "roles": ["object", "normalization"],
            "reference_id": "REF-PAPER",
            "producer_entity_id": "ENT-PRODUCER",
        }

        self.assertTrue(_semantic_component_exact_alias(canonical, duplicate))
        self.assertFalse(
            _semantic_component_exact_alias(
                canonical, {**duplicate, "producer_entity_id": "ENT-OTHER"}
            )
        )
        self.assertFalse(
            _semantic_component_exact_alias(
                canonical, {**duplicate, "definition": "A different object."}
            )
        )

    def test_reference_component_materialization_preserves_semantics_and_roles(self) -> None:
        existing = {
            "id": "SEM-PLANNED",
            "evidence_kind": "reference-definition",
            "reference_id": "REF-PAPER",
            "definition": "The exact planned mathematical object.",
            "roles": ["object"],
        }
        expected = {
            "id": "SEM-PLANNED",
            "evidence_kind": "lean-definition",
            "declaration": "Demo.actualObject",
            "declaration_sha256": "a" * 64,
            "definition": "The exact planned mathematical object.",
            "roles": ["normalization"],
        }

        self.assertTrue(
            _materialize_planned_component(existing, expected, ["normalization"])
        )
        self.assertEqual(existing["evidence_kind"], "lean-definition")
        self.assertEqual(existing["declaration"], "Demo.actualObject")
        self.assertEqual(existing["roles"], ["normalization", "object"])
        self.assertNotIn("reference_id", existing)

    def test_checker_register_replace_repins_existing_attached_check(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-check-replace-") as raw:
            root = Path(raw)
            install_project(root, project_id="check-replace-project")
            write(root / "check.py", "print('PASS')\n")
            prefix = ["--project", str(root)]
            base = [
                *prefix,
                "checker",
                "register",
                "CHECK-REPLACE",
                "--edge",
                "EDGE-TARGET",
                "--kind",
                "formalization",
                "--input",
                "check.py",
                "--required-stdout-regex",
                "PASS",
            ]
            self.assertEqual(main([*base, "--command", sys.executable, "check.py"]), 0)
            write(root / "check.py", "print('PASS UPDATED')\n")
            self.assertEqual(
                main([*base, "--replace", "--command", sys.executable, "check.py"]),
                0,
            )
            checks = load_json(root / ".proof-engine" / "data" / "checks.json")
            rows = [row for row in checks["checks"] if row["id"] == "CHECK-REPLACE"]
            self.assertEqual(len(rows), 1)
            self.assertEqual(rows[0]["inputs"][0]["sha256"], sha256_file(root / "check.py"))

    def test_reference_refresh_repins_bytes_and_preserves_semantics(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-reference-refresh-") as raw:
            root = Path(raw)
            install_project(root, project_id="reference-refresh-project")
            write(root / "paper.md", "fixed theorem statement\n")
            prefix = ["--project", str(root)]
            self.assertEqual(
                main(
                    [
                        *prefix,
                        "reference",
                        "pin",
                        "REF-CORRECTED",
                        "--edge",
                        "EDGE-TARGET",
                        "--path",
                        "paper.md",
                        "--kind",
                        "project-paper-proof",
                        "--locator",
                        "Section 1",
                        "--anchor",
                        "fixed theorem statement",
                        "--taint",
                        "Demo.referenceGate",
                    ]
                ),
                0,
            )
            references_path = root / ".proof-engine" / "data" / "references.json"
            before = load_json(references_path)["references"][0]
            semantic_before = {
                key: value for key, value in before.items()
                if key not in {"sha256", "refresh_history"}
            }

            write(
                root / "paper.md",
                "fixed theorem statement\ncorrected object-level explanation\n",
            )
            self.assertEqual(
                main(
                    [
                        *prefix,
                        "reference",
                        "refresh",
                        "REF-CORRECTED",
                        "--reason",
                        "Correct an object-level statement without changing the citation.",
                    ]
                ),
                0,
            )
            after = load_json(references_path)["references"][0]
            semantic_after = {
                key: value for key, value in after.items()
                if key not in {"sha256", "refresh_history"}
            }
            self.assertEqual(semantic_after, semantic_before)
            self.assertEqual(after["sha256"], sha256_file(root / "paper.md"))
            self.assertEqual(len(after["refresh_history"]), 1)
            changes = after["refresh_history"][0]["changes"]
            self.assertEqual(len(changes), 1)
            self.assertEqual(changes[0]["field"], "source")
            self.assertEqual(changes[0]["old_sha256"], before["sha256"])
            self.assertEqual(
                changes[0]["new_sha256"], after["sha256"]
            )

    def test_reference_pin_rejects_text_anchor_on_binary_snapshot(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-reference-binary-") as raw:
            root = Path(raw)
            install_project(root, project_id="reference-binary-project")
            (root / "paper.pdf").write_bytes(b"%PDF-1.7\n\xbf\x00binary\n")
            result = main(
                [
                    "--project",
                    str(root),
                    "reference",
                    "pin",
                    "REF-BINARY",
                    "--edge",
                    "EDGE-TARGET",
                    "--path",
                    "paper.pdf",
                    "--kind",
                    "published-source-exact",
                    "--locator",
                    "Theorem 1",
                    "--anchor",
                    "Theorem 1",
                ]
            )
            self.assertEqual(result, 2)
            references = load_json(
                root / ".proof-engine" / "data" / "references.json"
            )
            self.assertEqual(references["references"], [])

    def test_reference_refresh_rejects_anchor_drift(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-reference-anchor-") as raw:
            root = Path(raw)
            install_project(root, project_id="reference-anchor-project")
            write(root / "paper.md", "pinned anchor\n")
            prefix = ["--project", str(root)]
            self.assertEqual(
                main(
                    [
                        *prefix,
                        "reference",
                        "pin",
                        "REF-ANCHOR",
                        "--edge",
                        "EDGE-TARGET",
                        "--path",
                        "paper.md",
                        "--locator",
                        "Section 1",
                        "--anchor",
                        "pinned anchor",
                    ]
                ),
                0,
            )
            write(root / "paper.md", "anchor removed\n")
            references_path = root / ".proof-engine" / "data" / "references.json"
            old_digest = load_json(references_path)["references"][0]["sha256"]
            self.assertEqual(
                main(
                    [
                        *prefix,
                        "reference",
                        "refresh",
                        "REF-ANCHOR",
                        "--reason",
                        "This correction accidentally removed the pinned anchor.",
                    ]
                ),
                2,
            )
            self.assertEqual(
                load_json(references_path)["references"][0]["sha256"], old_digest
            )

    def test_frontier_structural_filter_leaves_target_lint_to_focused_build(self) -> None:
        errors = [
            "Lean semantic plan drifted; review and refreeze before building",
            (
                "Lean syntax optimization violation at Project/Unrelated.lean:10: "
                "largeDefinition is expanded 2 times in one declaration"
            ),
        ]
        self.assertEqual(
            _structural_lean_errors(errors),
            ["Lean semantic plan drifted; review and refreeze before building"],
        )

    def test_route_lineage_keeps_live_child_after_parent_death(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-route-lineage-") as raw:
            root = Path(raw)
            install_project(root, project_id="route-lineage-project")
            write(root / "route.md", "exact route and transition evidence\n")
            write(root / "no-go.md", "parent transform fails locally\n")
            prefix = ["--project", str(root)]

            def run(*parts: str) -> None:
                self.assertEqual(main([*prefix, *parts]), 0, parts)

            run("edge", "activate", "EDGE-TARGET", "--owner", "lineage-test")
            run(
                "route", "register", "ROUTE-PARENT",
                "--edge", "EDGE-TARGET", "--status", "active",
                "--object", "exact-target", "--transform", "parent-transform",
                "--interface", "target-interface", "--failure", "parent-obstruction",
                "--evidence", "route.md",
            )
            run(
                "route", "register", "ROUTE-CHILD",
                "--edge", "EDGE-TARGET", "--status", "unclaimed",
                "--lineage-kind", "child", "--predecessor", "ROUTE-PARENT",
                "--object", "exact-target", "--transform", "child-transform",
                "--interface", "target-interface", "--failure", "not-yet-tested",
                "--evidence", "route.md",
            )
            run(
                "route", "retire", "ROUTE-PARENT", "--reason",
                "The parent transform is disproved, but its child remains live.",
                "--evidence", "no-go.md",
            )
            run("route", "activate", "ROUTE-CHILD", "--owner", "lineage-child")
            run("render")

            status = load_json(root / ".proof-engine" / "generated" / "status.json")
            self.assertEqual(status["route_lineage_root_ids"], ["ROUTE-PARENT"])
            self.assertEqual(status["route_lineage_leaf_ids"], ["ROUTE-CHILD"])
            self.assertEqual(status["live_route_lineage_leaf_ids"], ["ROUTE-CHILD"])
            self.assertEqual(status["research_state"], "open")

    def test_route_retirement_invalidates_positive_assertion_and_attests_negative(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-route-retirement-") as raw:
            root = Path(raw)
            install_project(root, project_id="route-retirement-project")
            write(root / "route.md", "positive finite transport\n")
            write(root / "retirement.md", "exact local retirement reason\n")
            prefix = ["--project", str(root)]
            self.assertEqual(
                main(
                    [
                        *prefix,
                        "route",
                        "register",
                        "ROUTE-RETIRE",
                        "--edge",
                        "EDGE-TARGET",
                        "--status",
                        "unclaimed",
                        "--object",
                        "exact object",
                        "--transform",
                        "positive transform",
                        "--interface",
                        "exact interface",
                        "--failure",
                        "local obstruction",
                        "--evidence",
                        "route.md",
                    ]
                ),
                0,
            )
            routes_path = root / ".proof-engine" / "data" / "routes.json"
            payload = load_json(routes_path)
            route = next(row for row in payload["routes"] if row["id"] == "ROUTE-RETIRE")
            route["assertion_evidence"] = {
                "mode": "machine",
                "subject_sha256": assertion_subject_sha256(route),
                "statement": {
                    "path": "route.md",
                    "sha256": route["evidence_sha256"],
                },
                "check_ids": ["CHECK-OLD-POSITIVE"],
                "reference_ids": [],
            }
            atomic_write_json(routes_path, payload)
            self.assertEqual(
                main(
                    [
                        *prefix,
                        "route",
                        "retire",
                        "ROUTE-RETIRE",
                        "--reason",
                        "The positive transform has a local exact obstruction.",
                        "--evidence",
                        "retirement.md",
                    ]
                ),
                0,
            )
            retired = next(
                row
                for row in load_json(routes_path)["routes"]
                if row["id"] == "ROUTE-RETIRE"
            )
            self.assertNotIn("assertion_evidence", retired)
            self.assertEqual(
                retired["retirement_invalidated_assertion_evidence"]["previous"]["mode"],
                "machine",
            )
            self.assertEqual(
                main(
                    [
                        *prefix,
                        "route",
                        "attest-retirement",
                        "ROUTE-RETIRE",
                        "--reviewer",
                        "test-auditor",
                        "--scope",
                        "The reviewed artifact supports only the exact local retirement reason.",
                    ]
                ),
                0,
            )
            attested = next(
                row
                for row in load_json(routes_path)["routes"]
                if row["id"] == "ROUTE-RETIRE"
            )
            evidence = attested["assertion_evidence"]
            self.assertEqual(evidence["mode"], "reviewed-artifact")
            self.assertEqual(evidence["check_ids"], [])
            self.assertEqual(evidence["statement"]["path"], "retirement.md")
            self.assertEqual(
                evidence["subject_sha256"], assertion_subject_sha256(attested)
            )

    def test_route_refresh_repins_evidence_without_semantic_drift(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-route-refresh-") as raw:
            root = Path(raw)
            install_project(root, project_id="route-refresh-project")
            write(root / "route.md", "exact route evidence\n")
            prefix = ["--project", str(root)]
            self.assertEqual(
                main(
                    [
                        *prefix,
                        "route",
                        "register",
                        "ROUTE-REFRESH",
                        "--edge",
                        "EDGE-TARGET",
                        "--status",
                        "candidate",
                        "--object",
                        "exact object",
                        "--transform",
                        "exact transform",
                        "--interface",
                        "exact interface",
                        "--failure",
                        "open obstruction",
                        "--evidence",
                        "route.md",
                    ]
                ),
                0,
            )
            routes_path = root / ".proof-engine" / "data" / "routes.json"
            before = load_json(routes_path)["routes"][0]
            before["assertion_evidence"] = {
                "subject_sha256": assertion_subject_sha256(before),
                "artifacts": [
                    {"path": "route.md", "sha256": before["evidence_sha256"]}
                ],
                "statement": {
                    "path": "route.md",
                    "sha256": before["evidence_sha256"],
                },
            }
            payload = load_json(routes_path)
            payload["routes"][0] = before
            atomic_write_json(routes_path, payload)
            semantic_before = {
                key: value
                for key, value in before.items()
                if key not in {"evidence_sha256", "refresh_history", "assertion_evidence"}
            }
            write(root / "route.md", "exact route evidence\ncorrected explanation\n")
            self.assertEqual(
                main(
                    [
                        *prefix,
                        "route",
                        "refresh",
                        "ROUTE-REFRESH",
                        "--reason",
                        "Correct the evidence bytes without changing the route.",
                    ]
                ),
                0,
            )
            after = load_json(routes_path)["routes"][0]
            semantic_after = {
                key: value
                for key, value in after.items()
                if key not in {"evidence_sha256", "refresh_history", "assertion_evidence"}
            }
            self.assertEqual(semantic_after, semantic_before)
            self.assertEqual(after["evidence_sha256"], sha256_file(root / "route.md"))
            self.assertEqual(len(after["refresh_history"]), 1)
            self.assertEqual(
                after["assertion_evidence"]["subject_sha256"],
                assertion_subject_sha256(after),
            )
            self.assertEqual(
                after["assertion_evidence"]["artifacts"][0]["sha256"],
                after["evidence_sha256"],
            )
            after["assertion_evidence"]["subject_sha256"] = "0" * 64
            payload = load_json(routes_path)
            payload["routes"][0] = after
            atomic_write_json(routes_path, payload)
            self.assertEqual(
                main(
                    [
                        *prefix,
                        "route",
                        "refresh",
                        "ROUTE-REFRESH",
                        "--reason",
                        "Repair a stale assertion subject binding.",
                    ]
                ),
                0,
            )
            rebound = load_json(routes_path)["routes"][0]
            self.assertEqual(
                rebound["assertion_evidence"]["subject_sha256"],
                assertion_subject_sha256(rebound),
            )
            self.assertEqual(len(rebound["refresh_history"]), 2)

    def test_binding_cli_accepts_reference_free_project_proof(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-reference-free-") as raw:
            root = Path(raw)
            install_project(root, project_id="reference-free-project")
            write(root / "proof.txt", "project proof object\n")
            write(root / "statement.txt", "project theorem statement\n")
            write(root / "source.tex", "canonical project source\n")
            self.assertEqual(
                main(
                    [
                        "--project",
                        str(root),
                        "binding",
                        "add",
                        "BIND-PROJECT",
                        "--edge",
                        "EDGE-TARGET",
                        "--object",
                        "proof.txt",
                        "--statement",
                        "statement.txt",
                        "--source",
                        "source.tex",
                        "--check",
                        "CHECK-PROJECT",
                    ]
                ),
                0,
            )
            bindings = load_json(root / ".proof-engine" / "data" / "bindings.json")
            self.assertEqual(bindings["bindings"][0]["reference_ids"], [])

    def test_route_death_stays_local_until_two_exhaustion_gates_pass(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-branch-death-") as raw:
            root = Path(raw)
            install_project(root, project_id="branch-death-project")
            write(root / "attempt.md", "candidate route\n")
            write(
                root / "no-go.md",
                "The exact transform fails, but this does not classify other transforms.\n",
            )
            prefix = ["--project", str(root)]

            def run(*parts: str) -> None:
                self.assertEqual(main([*prefix, *parts]), 0, parts)

            run("edge", "activate", "EDGE-TARGET", "--owner", "branch-test")
            run(
                "route",
                "register",
                "ROUTE-FAILED",
                "--edge",
                "EDGE-TARGET",
                "--status",
                "active",
                "--object",
                "exact-target",
                "--transform",
                "failed-transform",
                "--interface",
                "target-interface",
                "--failure",
                "literal-obstruction",
                "--evidence",
                "attempt.md",
            )
            run(
                "route",
                "retire",
                "ROUTE-FAILED",
                "--reason",
                "The literal transform is disproved.",
                "--evidence",
                "no-go.md",
            )

            graph = load_json(root / ".proof-engine" / "data" / "graph.json")
            self.assertEqual(graph["edges"][0]["status"], "unclaimed")
            self.assertEqual(graph["edges"][0]["evidence"]["routes"], [])
            status = load_json(root / ".proof-engine" / "generated" / "status.json")
            self.assertEqual(status["research_state"], "open")
            self.assertEqual(status["route_local_dead_edge_ids"], ["EDGE-TARGET"])
            self.assertEqual(status["frontier_edge_ids"], ["EDGE-TARGET"])

            run(
                "route",
                "register",
                "ROUTE-SIBLING",
                "--edge",
                "EDGE-TARGET",
                "--status",
                "unclaimed",
                "--object",
                "exact-target",
                "--transform",
                "sibling-transform",
                "--interface",
                "target-interface",
                "--failure",
                "not-yet-tested",
                "--evidence",
                "attempt.md",
            )
            retire_edge = [
                *prefix,
                "edge",
                "retire",
                "EDGE-TARGET",
                "--reason",
                "All admissible transforms for this exact edge are classified.",
                "--basis",
                "logical-classification",
                "--evidence",
                "no-go.md",
            ]
            self.assertEqual(main(retire_edge), 2)
            graph = load_json(root / ".proof-engine" / "data" / "graph.json")
            self.assertEqual(graph["edges"][0]["evidence"]["routes"], [])
            run(
                "route",
                "activate",
                "ROUTE-SIBLING",
                "--owner",
                "sibling-test",
            )
            graph = load_json(root / ".proof-engine" / "data" / "graph.json")
            self.assertEqual(graph["edges"][0]["status"], "active")
            self.assertEqual(
                graph["edges"][0]["evidence"]["routes"], ["ROUTE-SIBLING"]
            )
            run("route", "release", "ROUTE-SIBLING")
            run(
                "route",
                "retire",
                "ROUTE-SIBLING",
                "--reason",
                "The sibling transform is also disproved.",
                "--evidence",
                "no-go.md",
            )

            self.assertEqual(main(retire_edge), 0)
            graph = load_json(root / ".proof-engine" / "data" / "graph.json")
            self.assertEqual(graph["edges"][0]["evidence"]["routes"], [])
            status = load_json(root / ".proof-engine" / "generated" / "status.json")
            self.assertEqual(status["research_state"], "open")
            self.assertEqual(status["expansion_required_claim_ids"], ["CLAIM-TARGET"])

            run(
                "claim",
                "exhaust",
                "CLAIM-TARGET",
                "--reason",
                "Every incoming logical edge is exhausted and the list is complete.",
                "--basis",
                "finite-complete-enumeration",
                "--evidence",
                "no-go.md",
            )
            status = load_json(root / ".proof-engine" / "generated" / "status.json")
            self.assertEqual(status["research_state"], "exhausted")
            self.assertTrue(status["target_exhausted"])
            self.assertEqual(main([*prefix, "check"]), 0)

    def test_cli_sets_structured_attribution(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-attribution-") as raw:
            root = Path(raw)
            install_project(root, project_id="attribution-project")
            attribution = {
                "statement_origin": "project",
                "proof_origin": "project",
                "external_creators": [],
                "project_creators": ["project-authors"],
                "source_reference_ids": [],
                "project_contributions": ["new-proof"],
                "note": "Project proof of the target edge.",
            }
            atomic_write_json(root / "edge-attribution.json", attribution)
            self.assertEqual(
                main(
                    [
                        "--project",
                        str(root),
                        "attribution",
                        "set",
                        "edge",
                        "EDGE-TARGET",
                        "--file",
                        "edge-attribution.json",
                    ]
                ),
                0,
            )
            graph = load_json(root / ".proof-engine" / "data" / "graph.json")
            self.assertEqual(graph["edges"][0]["attribution"], attribution)

    def test_cli_can_build_and_earn_complete_edge(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-cli-") as raw:
            root = Path(raw)
            install_project(
                root,
                project_id="cli-project",
                semantic_interface_mode="audit",
            )
            config_path = root / ".proof-engine" / "config.json"
            config = load_json(config_path)
            config["policy"]["positive_required_any_check_kinds"] = ["script"]
            config["policy"]["independent_review_policy"] = {
                "enabled": False,
                "reason": "legacy synthetic CLI fixture has no separate reviewer",
            }
            config["policy"]["kernel_composition_policy"] = {
                "mode": "audit",
                "reason": "legacy synthetic CLI fixture has no Lean entity graph",
            }
            config["policy"]["definition_gate_policy"]["mode"] = "audit"
            for polarity in ("root", "positive", "negative"):
                config["policy"]["assertion_evidence_policy"][polarity][
                    "required"
                ] = False
            atomic_write_json(config_path, config)
            write(root / "reference.txt", "EXACT-REFERENCE\n")
            write(root / "proof.txt", "proof object\n")
            write(root / "statement.txt", "exact statement\n")
            write(root / "source.tex", "canonical manuscript statement\n")
            write(root / "strength.md", "exact implication\n")
            write(root / "scope.md", "not a harder surrogate\n")
            write(root / "resource.md", "unique budget use\n")
            write(root / "route.md", "new route\n")
            write(root / "check.py", "print('CHECK-PASS')\n")
            atomic_write_json(
                root / "reference-contract.json",
                {
                    "schema_version": 1,
                    "reference_id": "REF-CLI",
                    "theorem_id": "Synthetic theorem",
                    "source_locator": "synthetic",
                    "conclusion": "synthetic conclusion",
                    "requirements": [
                        {"id": "REQ-EXACT", "statement": "exact source hypothesis"}
                    ],
                },
            )
            atomic_write_json(
                root / "reference-contract-manifest.json",
                {
                    "schema_version": 1,
                    "binding_id": "BIND-CLI",
                    "references": [
                        {
                            "reference_id": "REF-CLI",
                            "contract_sha256": sha256_file(
                                root / "reference-contract.json"
                            ),
                            "requirement_mappings": [
                                {
                                    "requirement_id": "REQ-EXACT",
                                    "mode": "exact",
                                    "consumer_clause": "exact source hypothesis",
                                    "review": "The consumer keeps the exact hypothesis.",
                                }
                            ],
                        }
                    ],
                },
            )

            prefix = ["--project", str(root)]

            def run(*parts: str) -> None:
                self.assertEqual(main([*prefix, *parts]), 0, parts)

            run("edge", "activate", "EDGE-TARGET", "--owner", "cli-test")
            run(
                "reference",
                "pin",
                "REF-CLI",
                "--edge",
                "EDGE-TARGET",
                "--path",
                "reference.txt",
                "--locator",
                "synthetic",
                "--anchor",
                "EXACT-REFERENCE",
                "--contract",
                "reference-contract.json",
            )
            run(
                "checker",
                "register",
                "CHECK-CLI",
                "--edge",
                "EDGE-TARGET",
                "--kind",
                "script",
                "--input",
                "check.py",
                "--input",
                "proof.txt",
                "--input",
                "statement.txt",
                "--input",
                "source.tex",
                "--input",
                "reference.txt",
                "--input",
                "reference-contract.json",
                "--input",
                "reference-contract-manifest.json",
                "--required-stdout-regex",
                "CHECK-PASS",
                "--command",
                sys.executable,
                "check.py",
            )
            run(
                "binding",
                "add",
                "BIND-CLI",
                "--edge",
                "EDGE-TARGET",
                "--object",
                "proof.txt",
                "--statement",
                "statement.txt",
                "--source",
                "source.tex",
                "--reference",
                "REF-CLI",
                "--reference-contract-manifest",
                "reference-contract-manifest.json",
                "--check",
                "CHECK-CLI",
            )
            run(
                "strength",
                "add",
                "STRENGTH-CLI",
                "--edge",
                "EDGE-TARGET",
                "--evidence",
                "strength.md",
            )
            run(
                "scope",
                "approve",
                "SCOPE-CLI",
                "--edge",
                "EDGE-TARGET",
                "--reviewer",
                "cli-test",
                "--allow-direct-target",
                "--evidence",
                "scope.md",
            )
            run(
                "resource",
                "add",
                "RESOURCE-CLI",
                "--kind",
                "proof-budget",
                "--capacity",
                "1",
            )
            run(
                "resource",
                "consume",
                "USE-CLI",
                "--edge",
                "EDGE-TARGET",
                "--resource",
                "RESOURCE-CLI",
                "--amount",
                "1",
                "--unique-key",
                "target-cell",
                "--evidence",
                "resource.md",
            )
            run(
                "route",
                "register",
                "ROUTE-CLI",
                "--edge",
                "EDGE-TARGET",
                "--status",
                "candidate",
                "--object",
                "target-object",
                "--transform",
                "exact-transform",
                "--interface",
                "formal-check",
                "--failure",
                "none-identified",
                "--evidence",
                "route.md",
            )
            run("edge", "candidate", "EDGE-TARGET")
            run("check", "--run")
            pending = ".proof-engine/transitions/pending/cli.json"
            run("transition", "prepare", "EDGE-TARGET", "--output", pending)
            run("transition", "apply", pending)
            graph = load_json(root / ".proof-engine" / "data" / "graph.json")
            self.assertEqual(graph["edges"][0]["status"], "earned")
            write(root / "source.tex", "drifted manuscript statement\n")
            self.assertEqual(main([*prefix, "status"]), 2)
            self.assertEqual(main([*prefix, "render"]), 2)


if __name__ == "__main__":
    unittest.main()
