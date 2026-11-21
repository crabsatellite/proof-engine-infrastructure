from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "src"))

from proof_engine.build_gate import run_project_build
from proof_engine.errors import ValidationError
from proof_engine.gates import check_project, run_registered_check
from proof_engine.installer import install_project
from proof_engine.io import atomic_write_json, load_json, sha256_file
from proof_engine.migration import build_legacy_v3_initial_data
from proof_engine.paths import ProjectPaths


def write(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")


def legacy_graph() -> dict[str, object]:
    return {
        "schema_version": 3,
        "graph_id": "legacy-example",
        "root_claim_ids": ["CLAIM-ROOT"],
        "manuscript_target_claim_id": "CLAIM-TARGET",
        "project_target_claim_id": "CLAIM-TARGET",
        "claims": [
            {"id": "CLAIM-ROOT", "title": "Root", "kind": "root"},
            {"id": "CLAIM-TARGET", "title": "Exact target", "kind": "target"},
        ],
        "edges": [
            {
                "id": "EDGE-TARGET",
                "title": "Legacy target route",
                "inputs": ["CLAIM-ROOT"],
                "output": "CLAIM-TARGET",
                "subproject": "research/edge-target",
                "acceptance": "Prove the exact target.",
                "route_fingerprint": {
                    "object": "exact-target",
                    "transform": "legacy-transform",
                    "interface": "direct-target",
                    "failure": "legacy-route-did-not-close",
                },
                "claim": {"status": "released", "owner_thread": None},
                "scope_contract": {
                    "role": "legacy-open-route",
                    "recommended_action": "keep",
                },
            }
        ],
    }


class MigrationBuildTest(unittest.TestCase):
    def test_legacy_migration_preserves_routes_but_imports_no_earned_state(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-migrate-") as raw:
            root = Path(raw)
            source = root / "legacy" / "proof-graph.json"
            source.parent.mkdir(parents=True)
            atomic_write_json(source, legacy_graph())
            payloads, receipt = build_legacy_v3_initial_data(
                root,
                source,
                project_id="migration-test",
                target_claim_id="CLAIM-TARGET",
                normalization="test-canonical",
                origin="crabsatellite/proof-engine-infrastructure",
                allowed_check_kinds=["script", "certificate"],
                forbidden_input_prefixes=["lean"],
            )
            install_project(root, project_id="migration-test", initial_data=payloads)
            paths = ProjectPaths.discover(root)
            check_project(paths)
            graph = load_json(paths.graph)
            routes = load_json(paths.routes)["routes"]
            self.assertEqual(graph["edges"][0]["status"], "unclaimed")
            self.assertEqual(routes[0]["status"], "retired")
            self.assertEqual(receipt["earned_edge_count"], 0)
            self.assertEqual(receipt["route_fingerprint_count"], 1)
            self.assertEqual(
                routes[0]["evidence_sha256"],
                sha256_file(root / ".proof-engine/migration/legacy-proof-graph-v3.json"),
            )

    def test_build_gate_requires_document_markers_and_runs_steps(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-build-") as raw:
            root = Path(raw)
            install_project(root, project_id="build-test")
            self.assertTrue((root / ".proof-engine" / ".gitignore").is_file())
            self.assertIn(
                ".proof-engine/.gitignore",
                load_json(root / ".proof-engine" / "install.json")["managed_files"],
            )
            ignored = (root / ".proof-engine" / ".gitignore").read_text(
                encoding="utf-8"
            )
            self.assertIn("data/.lean-plan-lock.json.*", ignored)
            self.assertIn("generated/.lean-live-manifest-index.json.*", ignored)
            self.assertIn("generated/_*", ignored)
            write(root / "README.md", "proof-engine.ps1 build\n")
            paths = ProjectPaths.discover(root)
            atomic_write_json(
                paths.build,
                {
                    "schema_version": 1,
                    "required_documents": [
                        {"path": "README.md", "markers": ["proof-engine.ps1 build"]}
                    ],
                    "steps": [
                        {
                            "id": "SMOKE",
                            "command": [sys.executable, "-c", "print('BUILD-GATE-PASS')"],
                            "cwd": ".",
                            "required_stdout_regex": "BUILD-GATE-PASS",
                        }
                    ],
                },
            )
            count, receipts = run_project_build(paths)
            self.assertEqual(count, 1)
            self.assertEqual([item.step_id for item in receipts], ["SMOKE"])
            write(root / "README.md", "stale docs\n")
            with self.assertRaises(ValidationError):
                run_project_build(paths)

    def test_failed_build_and_check_show_bounded_stdout_and_stderr(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-diagnostics-") as raw:
            root = Path(raw)
            install_project(root, project_id="diagnostics-test")
            write(root / "README.md", "diagnostic input\n")
            paths = ProjectPaths.discover(root)
            failing_command = [
                sys.executable,
                "-c",
                (
                    "import sys; "
                    "print('ACTIONABLE-STDOUT-ERROR'); "
                    "print('CONTEXT-STDERR-WARNING', file=sys.stderr); "
                    "raise SystemExit(7)"
                ),
            ]
            atomic_write_json(
                paths.build,
                {
                    "schema_version": 1,
                    "required_documents": [],
                    "steps": [
                        {
                            "id": "FAIL-BOTH-STREAMS",
                            "command": failing_command,
                            "cwd": ".",
                            "required_exit_code": 0,
                        }
                    ],
                },
            )
            with self.assertRaises(ValidationError) as build_failure:
                run_project_build(paths)
            self.assertIn("ACTIONABLE-STDOUT-ERROR", str(build_failure.exception))
            self.assertIn("CONTEXT-STDERR-WARNING", str(build_failure.exception))

            atomic_write_json(
                paths.checks,
                {
                    "schema_version": 1,
                    "checks": [
                        {
                            "id": "CHECK-FAIL-BOTH-STREAMS",
                            "kind": "script",
                            "command": failing_command,
                            "cwd": ".",
                            "required_exit_code": 0,
                            "assumptions": [],
                            "inputs": [
                                {
                                    "path": "README.md",
                                    "sha256": sha256_file(root / "README.md"),
                                    "forbidden_tokens": [],
                                }
                            ],
                        }
                    ],
                },
            )
            with self.assertRaises(ValidationError) as check_failure:
                run_registered_check(paths, "CHECK-FAIL-BOTH-STREAMS")
            self.assertIn("ACTIONABLE-STDOUT-ERROR", str(check_failure.exception))
            self.assertIn("CONTEXT-STDERR-WARNING", str(check_failure.exception))

    def test_tex_only_policy_rejects_formalization_checks(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-policy-") as raw:
            root = Path(raw)
            install_project(
                root,
                project_id="policy-test",
                allowed_check_kinds=["script", "certificate"],
                forbidden_input_prefixes=["lean"],
            )
            write(root / "lean" / "Main.lean", "theorem t : True := by trivial\n")
            paths = ProjectPaths.discover(root)
            atomic_write_json(
                paths.checks,
                {
                    "schema_version": 1,
                    "checks": [
                        {
                            "id": "LEAN",
                            "kind": "formalization",
                            "command": [sys.executable, "-c", "print('pass')"],
                            "cwd": ".",
                            "inputs": [
                                {
                                    "path": "lean/Main.lean",
                                    "sha256": sha256_file(root / "lean" / "Main.lean"),
                                    "forbidden_tokens": [],
                                }
                            ],
                            "assumptions": [],
                        }
                    ],
                },
            )
            with self.assertRaises(ValidationError):
                check_project(paths)


if __name__ == "__main__":
    unittest.main()
