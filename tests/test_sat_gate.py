from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "src"))

from proof_engine.errors import ValidationError
from proof_engine.cli import main
from proof_engine.gates import (
    _validate_bindings,
    _validate_assertion_evidence,
    _validate_positive_check_kind_policy,
    assertion_subject_sha256,
    run_registered_check,
    validate_registered_check_contract,
)
from proof_engine.installer import install_project
from proof_engine.io import atomic_write_json, load_json, sha256_file
from proof_engine.paths import ProjectPaths


VERIFIER = """
import hashlib
import json
import pathlib
import sys

manifest = json.loads(pathlib.Path(sys.argv[1]).read_text(encoding="utf-8"))
contract = manifest["sat_contract"]
for role in (
    "problem_input",
    "encoder",
    "instance",
    "producer",
    "machine_output",
    "decoder",
    "verifier",
):
    pin = contract[role]
    data = pathlib.Path(pin["path"]).read_bytes()
    assert hashlib.sha256(data).hexdigest() == pin["sha256"]
instance = pathlib.Path(contract["instance"]["path"]).read_text(encoding="utf-8")
model = pathlib.Path(contract["machine_output"]["path"]).read_text(encoding="utf-8")
assert "1 0" in instance
assert "1 0" in model
print("SAT-GATE-PASS")
"""


class SatGateTest(unittest.TestCase):
    def test_assertion_subject_hash_ignores_refresh_history(self) -> None:
        subject = {
            "id": "ROUTE-DEMO",
            "fingerprint": {"object": "exact", "transform": "identity"},
        }
        refreshed = {
            **subject,
            "refresh_history": [
                {
                    "reason": "correct evidence bytes",
                    "old_sha256": "a" * 64,
                    "new_sha256": "b" * 64,
                }
            ],
        }
        self.assertEqual(
            assertion_subject_sha256(refreshed), assertion_subject_sha256(subject)
        )

    def setUp(self) -> None:
        self.temp = tempfile.TemporaryDirectory(prefix="proof-engine-sat-")
        self.root = Path(self.temp.name)
        install_project(self.root, project_id="sat-gate-test")
        self.paths = ProjectPaths.discover(self.root)
        self.subject = {
            "id": "EDGE-SAT",
            "inputs": ["CLAIM-ROOT"],
            "output": "CLAIM-TARGET",
            "acceptance": "SAT witness establishes exact finite claim.",
        }
        self._write("statement.txt", "SAT witness establishes exact finite claim.\n")
        self._write("semantic-interface.txt", "Exact finite Boolean instance interface.\n")
        self._write("problem-input.json", '{"variable": 1}\n')
        self._write("encoder.py", "# exact problem-to-CNF encoder\n")
        self._write("instance.cnf", "p cnf 1 1\n1 0\n")
        self._write("producer.py", "# deterministic SAT model producer\n")
        self._write("model.out", "s SATISFIABLE\nv 1 0\n")
        self._write("decoder.py", "# exact model-to-mathematical-output decoder\n")
        self._write("verifier.py", VERIFIER)
        self.command = [sys.executable, "verifier.py", "sat-manifest.json"]
        self.manifest = {
            "schema_version": 1,
            "subject_sha256": assertion_subject_sha256(self.subject),
            "statement": self._pin("statement.txt"),
            "check_ids": ["CHECK-SAT"],
            "reference_ids": [],
            "type_contract": {
                "object": "the exact one-variable finite instance",
                "scope": "this registered instance only",
                "normalization": "DIMACS variable 1 denotes the declared Boolean variable",
                "quantifiers": "there exists one satisfying assignment",
                "conclusion": "SAT witness establishes exact finite claim.",
            },
            "semantic_interface": {
                "kind": "sat-finite-instance",
                "interface_owner": "test fixture owner",
                "sealed_at": "2026-08-16T00:00:00Z",
                "output_claim_id": "CLAIM-TARGET",
                "input_claim_ids": ["CLAIM-ROOT"],
                "interface": self._pin("semantic-interface.txt"),
                "canonical_problem": self._pin("problem-input.json"),
            },
            "sat_contract": {
                "outcome": "sat",
                "output_kind": "model",
                "output_format": "dimacs-model",
                "problem_input": self._pin("problem-input.json"),
                "encoder": self._pin("encoder.py"),
                "instance": self._pin("instance.cnf"),
                "producer": self._pin("producer.py"),
                "machine_output": self._pin("model.out"),
                "decoder": self._pin("decoder.py"),
                "verifier": self._pin("verifier.py"),
                "verifier_command": self.command,
                "success_pattern": "SAT-GATE-PASS",
            },
        }
        atomic_write_json(self.root / "sat-manifest.json", self.manifest)
        self.manifest_pin = self._pin("sat-manifest.json")
        input_paths = [
            "statement.txt",
            "semantic-interface.txt",
            "problem-input.json",
            "encoder.py",
            "instance.cnf",
            "producer.py",
            "model.out",
            "decoder.py",
            "verifier.py",
            "sat-manifest.json",
        ]
        self.check = {
            "id": "CHECK-SAT",
            "kind": "sat",
            "command": self.command,
            "cwd": ".",
            "timeout_seconds": 30,
            "required_exit_code": 0,
            "required_stdout_regex": "SAT-GATE-PASS",
            "assumptions": [],
            "sat_manifest": self.manifest_pin,
            "semantic_interface_manifest": self.manifest_pin,
            "inputs": [
                {**self._pin(path), "forbidden_tokens": []}
                for path in input_paths
            ],
        }
        atomic_write_json(
            self.paths.checks,
            {"schema_version": 1, "checks": [self.check]},
        )

    def tearDown(self) -> None:
        self.temp.cleanup()

    def _write(self, relative: str, text: str) -> None:
        (self.root / relative).write_text(text, encoding="utf-8")

    def _pin(self, relative: str) -> dict[str, str]:
        return {"path": relative, "sha256": sha256_file(self.root / relative)}

    def _refresh_manifest_pin(self) -> None:
        pin = self._pin("sat-manifest.json")
        checks = load_json(self.paths.checks)
        check = checks["checks"][0]
        check["sat_manifest"] = pin
        check["semantic_interface_manifest"] = pin
        for value in check["inputs"]:
            if value["path"] == "sat-manifest.json":
                value["sha256"] = pin["sha256"]
        atomic_write_json(self.paths.checks, checks)
        self.check = check
        self.manifest_pin = pin

    def test_sat_gate_replays_and_binds_exact_machine_assertion(self) -> None:
        item = validate_registered_check_contract(self.paths, "CHECK-SAT")
        self.assertEqual(item["kind"], "sat")
        receipt, _ = run_registered_check(self.paths, "CHECK-SAT")
        self.assertEqual(receipt.exit_code, 0)
        self.assertIn("SAT-GATE-PASS", receipt.stdout_tail)

        subject = dict(self.subject)
        subject["assertion_evidence"] = {
            "mode": "machine",
            "subject_sha256": assertion_subject_sha256(subject),
            "statement": self._pin("statement.txt"),
            "reference_ids": [],
            "check_ids": ["CHECK-SAT"],
            "machine_binding_manifest": self.manifest_pin,
        }
        used = _validate_assertion_evidence(
            self.root,
            label="positive edge EDGE-SAT",
            subject=subject,
            references={},
            reference_contracts={},
            checks={"CHECK-SAT": self.check},
            allowed_modes={"machine"},
        )
        self.assertEqual(used, {"CHECK-SAT"})

    def test_sat_binding_rejects_a_different_edge_subject(self) -> None:
        binding = {
            "id": "BIND-SAT",
            "edge_id": "EDGE-SAT",
            "claim_id": "CLAIM-TARGET",
            "object": self._pin("statement.txt"),
            "statement": self._pin("statement.txt"),
            "reference_ids": [],
            "check_ids": ["CHECK-SAT"],
        }
        _validate_bindings(
            self.root,
            {"BIND-SAT": binding},
            {"EDGE-SAT": self.subject},
            {},
            {},
            {"CHECK-SAT": self.check},
            {"CLAIM-ROOT"},
            require_source=False,
            require_reference_contracts=False,
        )
        drifted_subject = dict(self.subject)
        drifted_subject["acceptance"] = "A broader statement not checked by SAT."
        with self.assertRaisesRegex(ValidationError, "binds another edge subject"):
            _validate_bindings(
                self.root,
                {"BIND-SAT": binding},
                {"EDGE-SAT": drifted_subject},
                {},
                {},
                {"CHECK-SAT": self.check},
                {"CLAIM-ROOT"},
                require_source=False,
                require_reference_contracts=False,
            )

    def test_unsat_requires_a_proof_certificate_output(self) -> None:
        self.manifest["sat_contract"]["outcome"] = "unsat"
        atomic_write_json(self.root / "sat-manifest.json", self.manifest)
        self._refresh_manifest_pin()
        with self.assertRaisesRegex(
            ValidationError,
            "unsat requires output_kind proof-certificate",
        ):
            validate_registered_check_contract(self.paths, "CHECK-SAT")

    def test_sat_manifest_and_verifier_must_be_command_bound(self) -> None:
        checks = load_json(self.paths.checks)
        checks["checks"][0]["command"] = [sys.executable, "verifier.py"]
        self.manifest["sat_contract"]["verifier_command"] = [
            sys.executable,
            "verifier.py",
        ]
        atomic_write_json(self.root / "sat-manifest.json", self.manifest)
        atomic_write_json(self.paths.checks, checks)
        self._refresh_manifest_pin()
        with self.assertRaisesRegex(ValidationError, "does not receive: sat_manifest"):
            validate_registered_check_contract(self.paths, "CHECK-SAT")

    def test_sat_gate_must_be_the_exact_machine_binding_manifest(self) -> None:
        atomic_write_json(self.root / "binding-copy.json", self.manifest)
        copy_pin = self._pin("binding-copy.json")
        self.check["inputs"].append({**copy_pin, "forbidden_tokens": []})
        subject = dict(self.subject)
        subject["assertion_evidence"] = {
            "mode": "machine",
            "subject_sha256": assertion_subject_sha256(subject),
            "statement": self._pin("statement.txt"),
            "reference_ids": [],
            "check_ids": ["CHECK-SAT"],
            "machine_binding_manifest": copy_pin,
        }
        with self.assertRaisesRegex(
            ValidationError,
            "does not use the exact machine binding manifest",
        ):
            _validate_assertion_evidence(
                self.root,
                label="positive edge EDGE-SAT",
                subject=subject,
                references={},
                reference_contracts={},
                checks={"CHECK-SAT": self.check},
                allowed_modes={"machine"},
            )

    def test_positive_policy_accepts_formalization_or_sat(self) -> None:
        policy = {
            "positive_required_check_kinds": [],
            "positive_required_any_check_kinds": ["formalization", "sat"],
        }
        checks = {
            "FORMAL": {"kind": "formalization"},
            "SAT": {"kind": "sat"},
            "SCRIPT": {"kind": "script"},
        }
        for check_id in ("FORMAL", "SAT"):
            _validate_positive_check_kind_policy(
                edge_id="EDGE-TARGET",
                check_ids=[check_id],
                checks=checks,
                policy=policy,
            )
        with self.assertRaisesRegex(ValidationError, "needs at least one"):
            _validate_positive_check_kind_policy(
                edge_id="EDGE-TARGET",
                check_ids=["SCRIPT"],
                checks=checks,
                policy=policy,
            )

    def test_new_project_policy_registers_sat_as_machine_option(self) -> None:
        policy = self.paths.config["policy"]
        self.assertIn("sat", policy["allowed_check_kinds"])
        self.assertEqual(policy["positive_required_check_kinds"], [])
        self.assertEqual(
            policy["positive_required_any_check_kinds"],
            ["formalization", "sat"],
        )

    def test_cli_sat_registration_auto_pins_manifest(self) -> None:
        atomic_write_json(
            self.paths.checks,
            {"schema_version": 1, "checks": []},
        )
        arguments = [
            "--project",
            str(self.root),
            "checker",
            "register",
            "CHECK-SAT",
            "--edge",
            "EDGE-TARGET",
            "--kind",
            "sat",
            "--sat-manifest",
            "sat-manifest.json",
            "--required-stdout-regex",
            "SAT-GATE-PASS",
        ]
        for relative in (
            "statement.txt",
            "semantic-interface.txt",
            "problem-input.json",
            "encoder.py",
            "instance.cnf",
            "producer.py",
            "model.out",
            "decoder.py",
            "verifier.py",
        ):
            arguments.extend(["--input", relative])
        arguments.extend(["--command", *self.command])
        self.assertEqual(main(arguments), 0)
        item = validate_registered_check_contract(self.paths, "CHECK-SAT")
        manifest_inputs = [
            value for value in item["inputs"] if value["path"] == "sat-manifest.json"
        ]
        self.assertEqual(manifest_inputs, [{**self.manifest_pin, "forbidden_tokens": []}])

    def test_cli_refresh_repairs_the_nested_sat_manifest_pin(self) -> None:
        checks = load_json(self.paths.checks)
        checks["checks"][0]["sat_manifest"]["sha256"] = "0" * 64
        atomic_write_json(self.paths.checks, checks)
        self.assertEqual(
            main(
                [
                    "--project",
                    str(self.root),
                    "checker",
                    "refresh",
                    "CHECK-SAT",
                ]
            ),
            0,
        )
        item = validate_registered_check_contract(self.paths, "CHECK-SAT")
        self.assertEqual(item["sat_manifest"], self.manifest_pin)


if __name__ == "__main__":
    unittest.main()
