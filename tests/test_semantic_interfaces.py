from __future__ import annotations

import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from proof_engine.errors import ValidationError
from proof_engine.gates import (
    _positive_reference_semantic_issues,
    _run_semantic_interface_probe,
    _semantic_interface_policy,
    _validate_check,
    check_project,
)
from proof_engine.installer import install_project
from proof_engine.io import atomic_write_json, load_json, sha256_file
from proof_engine.paths import ProjectPaths
from proof_engine.status import build_status, render_markdown


class SemanticInterfaceTest(unittest.TestCase):
    def setUp(self) -> None:
        self.temp = tempfile.TemporaryDirectory(prefix="proof-engine-semantic-")
        self.root = Path(self.temp.name)
        install_project(self.root, project_id="semantic-test")
        self.paths = ProjectPaths.discover(self.root)
        (self.root / "LeanProof").mkdir()
        self._write("statement.txt", "Exact target statement.\n")
        self._write(
            "LeanProof/Interface.lean",
            "namespace SemanticTest\naxiom inputClaim : InputType\nend SemanticTest\n",
        )
        self._write(
            "LeanProof/Proof.lean",
            "namespace SemanticTest\ntheorem endpoint : OutputType := by trivial\nend SemanticTest\n",
        )
        self.manifest = {
            "schema_version": 1,
            "subject_sha256": "0" * 64,
            "statement": self._pin("statement.txt"),
            "check_ids": ["CHECK-LEAN"],
            "reference_ids": [],
            "semantic_interface": {
                "kind": "lean-endpoint",
                "interface_owner": "semantic-test owner",
                "sealed_at": "2026-08-16T00:00:00Z",
                "output_claim_id": "CLAIM-TARGET",
                "interface": self._pin("LeanProof/Interface.lean"),
                "implementation": self._pin("LeanProof/Proof.lean"),
                "interface_module": "SemanticTest.Interface",
                "proof_module": "SemanticTest.Proof",
                "endpoint_fqn": "SemanticTest.endpoint",
                "expected_type_fqn": "SemanticTest.OutputType",
                "lean_root": "LeanProof",
                "timeout_seconds": 30,
                "input_claims": [
                    {
                        "claim_id": "CLAIM-ROOT",
                        "axiom_fqn": "SemanticTest.inputClaim",
                        "expected_type_fqn": "SemanticTest.InputType",
                    }
                ],
                "reference_axioms": [],
            },
        }
        atomic_write_json(self.root / "semantic-manifest.json", self.manifest)
        self.manifest_pin = self._pin("semantic-manifest.json")
        self.check = {
            "id": "CHECK-LEAN",
            "kind": "formalization",
            "command": ["lake", "env", "lean", "-M16384", "LeanProof/Proof.lean"],
            "cwd": ".",
            "timeout_seconds": 60,
            "required_exit_code": 0,
            "assumptions": [],
            "semantic_interface_manifest": self.manifest_pin,
            "inputs": [
                {**self._pin(relative), "forbidden_tokens": []}
                for relative in (
                    "statement.txt",
                    "LeanProof/Interface.lean",
                    "LeanProof/Proof.lean",
                    "semantic-manifest.json",
                )
            ],
        }

    def tearDown(self) -> None:
        self.temp.cleanup()

    def _write(self, relative: str, text: str) -> None:
        path = self.root / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    def _pin(self, relative: str) -> dict[str, str]:
        return {"path": relative, "sha256": sha256_file(self.root / relative)}

    def test_new_and_omitted_semantic_policies_enforce(self) -> None:
        policy = self.paths.config["policy"]
        self.assertEqual(policy["semantic_interface_policy"]["mode"], "enforce")
        self.paths.config["policy"]["definition_gate_policy"] = {"mode": "off"}
        missing = dict(self.check)
        missing.pop("semantic_interface_manifest")
        # A dormant registry check is not a mathematical assertion and creates
        # no migration obligation until an edge consumes it.
        _validate_check(self.root, "CHECK-LEAN", missing, policy)
        atomic_write_json(
            self.paths.checks,
            {"schema_version": 1, "checks": [missing]},
        )
        graph = load_json(self.paths.graph)
        graph["edges"][0]["status"] = "candidate"
        graph["edges"][0]["evidence"]["checks"] = ["CHECK-LEAN"]
        atomic_write_json(self.paths.graph, graph)
        with self.assertRaisesRegex(ValidationError, "no sealed semantic interface"):
            check_project(self.paths)
        legacy_policy = dict(policy)
        legacy_policy.pop("semantic_interface_policy")
        _validate_check(self.root, "CHECK-LEAN", missing, legacy_policy)
        self.assertEqual(_semantic_interface_policy(legacy_policy)["mode"], "enforce")

    def test_lean_probe_checks_exact_endpoint_and_axiom_surface(self) -> None:
        _validate_check(
            self.root,
            "CHECK-LEAN",
            self.check,
            self.paths.config["policy"],
        )

        def fake_probe(**kwargs: object) -> subprocess.CompletedProcess[str]:
            source = Path(kwargs["source_path"]).read_text(encoding="utf-8")
            self.assertIn(
                "#check (SemanticTest.endpoint : SemanticTest.OutputType)",
                source,
            )
            self.assertIn(
                "#check (SemanticTest.inputClaim : SemanticTest.InputType)",
                source,
            )
            return subprocess.CompletedProcess(
                [],
                0,
                "'SemanticTest.endpoint' depends on axioms: "
                "[SemanticTest.inputClaim]\n",
                "",
            )

        with patch(
            "proof_engine.gates.run_managed_lean_foundation_probe",
            side_effect=fake_probe,
        ):
            output = _run_semantic_interface_probe(
                self.root,
                "CHECK-LEAN",
                self.check,
            )
        self.assertIn(b"SemanticTest.inputClaim", output)

    def test_lean_probe_rejects_unconsumed_or_undeclared_axioms(self) -> None:
        completed = subprocess.CompletedProcess(
            [],
            0,
            "'SemanticTest.endpoint' depends on axioms: [SemanticTest.otherAxiom]\n",
            "",
        )
        with patch(
            "proof_engine.gates.run_managed_lean_foundation_probe",
            return_value=completed,
        ):
            with self.assertRaisesRegex(ValidationError, "axiom surface is not exact"):
                _run_semantic_interface_probe(self.root, "CHECK-LEAN", self.check)

    def test_positive_reference_strictness_is_auditable_then_enforceable(self) -> None:
        self._write("WORK.md", "project-authored source\n")
        reference = {
            "id": "REF-WORK",
            "kind": "literature",
            **self._pin("WORK.md"),
            "locator": "local",
        }
        contract = {
            "schema_version": 1,
            "reference_id": "REF-WORK",
            "source_locator": "local",
            "theorem_id": "untyped",
            "conclusion": "claim",
            "requirements": [],
        }
        audit = dict(self.paths.config["policy"])
        audit["semantic_interface_policy"] = {
            **audit["semantic_interface_policy"],
            "mode": "audit",
        }
        issues = _positive_reference_semantic_issues(
            self.root,
            ["REF-WORK"],
            {"REF-WORK": reference},
            {"REF-WORK": contract},
            audit,
        )
        self.assertTrue(any("project prose" in issue for issue in issues))
        with self.assertRaisesRegex(ValidationError, "semantic Reference Gate failed"):
            _positive_reference_semantic_issues(
                self.root,
                ["REF-WORK"],
                {"REF-WORK": reference},
                {"REF-WORK": contract},
                self.paths.config["policy"],
            )

    def test_status_labels_audit_without_calling_it_a_pass(self) -> None:
        graph = load_json(self.paths.graph)
        note = (
            "semantic interface audit only: 1 required checks are unsealed; "
            "0 positive Reference Gate issues; old machine receipts are not "
            "semantic acceptance"
        )
        payload = build_status(graph, gate_notes=[note])
        self.assertEqual(payload["semantic_interface_state"], "audit")
        rendered = render_markdown(payload)
        self.assertIn("Semantic interface: `audit`", rendered)
        self.assertIn("old machine receipts are not semantic acceptance", rendered)


if __name__ == "__main__":
    unittest.main()
