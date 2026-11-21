"""Synthetic negative-evidence transactions; no mathematical assertion is made."""
from pathlib import Path
import json
import os
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from proof_engine.cli import main
from proof_engine.errors import ValidationError
from proof_engine.gates import _validate_assertion_evidence, _validate_branch_exhaustion, assertion_subject_sha256
from proof_engine.installer import install_project
from proof_engine.io import atomic_write_json, load_json, sha256_file


class NegativeEvidenceTest(unittest.TestCase):
    def setUp(self):
        self.profile = patch.dict(os.environ, {"PROOF_ENGINE_CONFIG": ""})
        self.profile.start(); self.addCleanup(self.profile.stop)
        self.temp = tempfile.TemporaryDirectory(prefix="proof-engine-negative-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        install_project(self.root, project_id="synthetic-negative")
        config_path = self.root / ".proof-engine/config.json"
        config = load_json(config_path)
        config["policy"]["assertion_evidence_policy"]["negative"][
            "required"
        ] = False
        atomic_write_json(config_path, config)
        self.graph = self.root / ".proof-engine/data/graph.json"
        self.routes = self.root / ".proof-engine/data/routes.json"
        (self.root / "valid.md").write_text("Synthetic exact negative statement.\n", encoding="utf-8")
        (self.root / "blank.md").write_bytes(b"")

    def run_cli(self, *parts):
        return main(["--project", str(self.root), *parts])

    def pin(self, name):
        return {"path": name, "sha256": sha256_file(self.root / name)}

    def test_negative_writes_and_refresh_reject_empty_without_committing(self):
        self.assertEqual(self.run_cli("route", "register", "R", "--edge", "EDGE-TARGET",
                         "--status", "unclaimed", "--object", "synthetic", "--transform", "synthetic",
                         "--interface", "synthetic", "--failure", "synthetic", "--evidence", "valid.md"), 0)
        before = self.routes.read_bytes(), self.graph.read_bytes()
        for blank in (b"", b" \n\t"):
            (self.root / "blank.md").write_bytes(blank)
            self.assertEqual(self.run_cli("route", "retire", "R", "--reason", "synthetic",
                                         "--evidence", "blank.md"), 2)
            self.assertEqual((self.routes.read_bytes(), self.graph.read_bytes()), before)
        self.assertEqual(self.run_cli("route", "retire", "R", "--reason", "synthetic", "--evidence", "valid.md"), 0)
        (self.root / "blank.md").write_bytes(b"")
        before_graph = self.graph.read_bytes()
        self.assertEqual(self.run_cli("edge", "retire", "EDGE-TARGET", "--reason", "synthetic",
                                     "--basis", "finite-complete-enumeration", "--evidence", "blank.md"), 2)
        self.assertEqual(self.graph.read_bytes(), before_graph)
        self.assertEqual(self.run_cli("edge", "retire", "EDGE-TARGET", "--reason", "synthetic",
                                     "--basis", "finite-complete-enumeration", "--evidence", "valid.md"), 0)
        before_graph = self.graph.read_bytes()
        self.assertEqual(self.run_cli("claim", "exhaust", "CLAIM-TARGET", "--reason", "synthetic",
                                     "--basis", "finite-complete-enumeration", "--evidence", "blank.md"), 2)
        self.assertEqual(self.graph.read_bytes(), before_graph)
        self.assertEqual(self.run_cli("route", "attest-retirement", "R", "--reviewer", "fixture", "--scope", "synthetic"), 0)
        before_routes = self.routes.read_bytes()
        (self.root / "valid.md").write_bytes(b"")
        self.assertEqual(self.run_cli("route", "refresh", "R", "--reason", "synthetic correction"), 2)
        self.assertEqual(self.routes.read_bytes(), before_routes)
        # A raw ledger re-pin must not let attestation manufacture an empty statement.
        payload = load_json(self.routes); row = payload["routes"][0]
        row.pop("assertion_evidence"); row["evidence_sha256"] = sha256_file(self.root / "valid.md")
        atomic_write_json(self.routes, payload); before_routes = self.routes.read_bytes()
        self.assertEqual(self.run_cli("route", "attest-retirement", "R", "--reviewer", "fixture", "--scope", "synthetic"), 2)
        self.assertEqual(self.routes.read_bytes(), before_routes)

    def test_exact_statement_nonblank_and_empty_supporting_data_are_distinct(self):
        subject = {"id": "synthetic", "status": "retired"}
        subject["assertion_evidence"] = {
            "subject_sha256": assertion_subject_sha256(subject), "mode": "reviewed-artifact",
            "statement": self.pin("blank.md"), "artifacts": [self.pin("blank.md")],
            "reference_ids": [], "check_ids": [],
            "review": {"reviewer": "fixture", "reviewed_at": "synthetic", "scope": "synthetic only",
                       "verdict": "supports-exact-assertion"}}
        def validate():
            return _validate_assertion_evidence(self.root, label="synthetic", subject=subject,
                     references={}, reference_contracts={}, checks={}, allowed_modes={"reviewed-artifact"})
        for blank in (b"", b"\n \t", b"\xef\xbb\xbf", b"\xff"):
            (self.root / "blank.md").write_bytes(blank)
            subject["assertion_evidence"]["statement"] = self.pin("blank.md")
            with self.assertRaises(ValidationError): validate()
        (self.root / "blank.md").write_bytes(b"")
        subject["assertion_evidence"]["statement"] = self.pin("valid.md")
        subject["assertion_evidence"]["artifacts"] = [self.pin("blank.md")]
        self.assertEqual(validate(), set())

    def test_gate_rejects_raw_empty_exhaustion_certificates(self):
        graph = load_json(self.graph); edge = graph["edges"][0]; edge["status"] = "retired"
        routes = {"R": {"edge_id": "EDGE-TARGET", "status": "retired"}}
        def certificate(path, key, ids):
            return {"evidence_path": path, "evidence_sha256": sha256_file(self.root / path), key: ids}
        edge["exhaustion"] = certificate("blank.md", "covered_route_ids", ["R"])
        with self.assertRaisesRegex(ValidationError, "nonempty"):
            _validate_branch_exhaustion(self.root, graph, routes, required=True)
        edge["exhaustion"] = certificate("valid.md", "covered_route_ids", ["R"])
        target = next(x for x in graph["claims"] if x["id"] == "CLAIM-TARGET")
        target["exhaustion"] = certificate("blank.md", "covered_incoming_edge_ids", ["EDGE-TARGET"])
        with self.assertRaisesRegex(ValidationError, "nonempty"):
            _validate_branch_exhaustion(self.root, graph, routes, required=True)
        target["exhaustion"] = certificate("valid.md", "covered_incoming_edge_ids", ["EDGE-TARGET"])
        self.assertEqual(_validate_branch_exhaustion(self.root, graph, routes, required=True), (1, 1))
