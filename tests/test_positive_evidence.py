"""Synthetic statement/object integrity, including a script-only project policy."""
from pathlib import Path
import contextlib
import io
import os
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from tests import test_engine as fixtures
from proof_engine.cli import main
from proof_engine.errors import ValidationError
from proof_engine.gates import check_project
from proof_engine.io import atomic_write_json, load_json, sha256_file
from proof_engine.model import reachable_claims
from proof_engine.transition import apply, prepare


class PositiveEvidenceTest(unittest.TestCase):
    def setUp(self):
        self.profile = patch.dict(os.environ, {"PROOF_ENGINE_CONFIG": ""})
        self.profile.start(); self.addCleanup(self.profile.stop)
        self.case = fixtures.EngineTest("test_stale_transition_does_not_change_reachability")
        self.case.setUp(); self.addCleanup(self.case.tearDown)
        self.case._complete_candidate()
        self.root, self.paths = self.case.root, self.case.paths
        config = load_json(self.paths.config_path)
        config["policy"]["allowed_check_kinds"] = ["script"]
        config["policy"]["positive_required_any_check_kinds"] = []
        config["policy"]["semantic_interface_policy"]["mode"] = "enforce"
        atomic_write_json(self.paths.config_path, config)

    def snapshot(self):
        return {p: p.read_bytes() for p in (self.root / ".proof-engine/data").glob("*.json")}

    def rejects_without_write(self, command):
        before = self.snapshot(); output = io.StringIO()
        with contextlib.redirect_stderr(output), contextlib.redirect_stdout(output):
            result = main(["--project", str(self.root), *command])
        self.assertEqual(result, 2, output.getvalue())
        self.assertRegex(output.getvalue(), "nonempty|nonblank|UTF-8")
        self.assertEqual(self.snapshot(), before)

    def test_producers_and_refresh_reject_empty_semantic_artifacts(self):
        binding = load_json(self.paths.bindings)["bindings"][0]
        for role in ("object", "statement", "source"):
            path = self.root / binding[role]["path"]; original = path.read_bytes()
            try:
                for blank in (b"", b" \n\t"):
                    path.write_bytes(blank)
                    self.rejects_without_write(["binding", "add", "NEW-BIND", "--edge", "EDGE-TARGET",
                        "--object", binding["object"]["path"], "--statement", binding["statement"]["path"],
                        "--source", binding["source"]["path"], "--check", binding["check_ids"][0]])
                    self.rejects_without_write(["binding", "refresh", binding["id"], "--reason", "synthetic"])
            finally: path.write_bytes(original)
        (self.root / "blank.md").write_bytes(b"")
        commands = [
            ["strength", "add", "NEW-STRENGTH", "--edge", "EDGE-TARGET", "--evidence", "blank.md"],
            ["scope", "approve", "NEW-SCOPE", "--edge", "EDGE-TARGET", "--reviewer", "fixture",
             "--allow-direct-target", "--evidence", "blank.md"],
            ["resource", "consume", "NEW-USE", "--edge", "EDGE-TARGET", "--resource", "RESOURCE-1",
             "--amount", "1", "--unique-key", "new-cell", "--evidence", "blank.md"],
            ["route", "register", "NEW-ROUTE", "--edge", "EDGE-TARGET", "--status", "unclaimed",
             "--object", "synthetic", "--transform", "synthetic", "--interface", "synthetic",
             "--failure", "synthetic", "--evidence", "blank.md"],
        ]
        for command in commands: self.rejects_without_write(command)
        for category, path, key in (("strength", self.paths.strengths, "strengths"),
                                    ("scope", self.paths.scopes, "scopes"),
                                    ("route", self.paths.routes, "routes")):
            row = load_json(path)[key][0]; evidence = self.root / row["evidence_path"]
            original = evidence.read_bytes()
            try:
                evidence.write_bytes(b"")
                self.rejects_without_write([category, "refresh", row["id"], "--reason", "synthetic"])
            finally: evidence.write_bytes(original)

    def test_raw_repin_cannot_promote_empty_evidence_but_empty_check_data_is_valid(self):
        check_project(self.paths, run_checks=True, prospective_edge="EDGE-TARGET")
        pending = prepare(self.paths, "EDGE-TARGET")
        data_before = self.snapshot()
        names = ("proof.txt", "statement.txt", "source.tex", "strength.md", "scope.md", "resource.md", "route.md")
        files_before = {name: (self.root / name).read_bytes() for name in names}
        for name in names:
            for blank in (b"", b" \n\t"):
                with self.subTest(artifact=name, blank=blank):
                    (self.root / name).write_bytes(blank)
                    digest = sha256_file(self.root / name)
                    for path in data_before:
                        payload = load_json(path)
                        def repin(value):
                            if isinstance(value, dict):
                                if value.get("path") == name and "sha256" in value: value["sha256"] = digest
                                if value.get("evidence_path") == name: value["evidence_sha256"] = digest
                                for child in value.values(): repin(child)
                            elif isinstance(value, list):
                                for child in value: repin(child)
                        repin(payload); atomic_write_json(path, payload)
                    for replay in (False, True):
                        with self.assertRaisesRegex(ValidationError, "nonempty|nonblank"):
                            check_project(self.paths, run_checks=replay, prospective_edge="EDGE-TARGET")
                    with self.assertRaises(ValidationError): prepare(self.paths, "EDGE-TARGET")
                    with self.assertRaises(ValidationError): apply(self.paths, pending)
                    self.assertNotIn("CLAIM-TARGET", reachable_claims(load_json(self.paths.graph)))
                    (self.root / name).write_bytes(files_before[name])
                    for path, payload in data_before.items(): path.write_bytes(payload)
        # A zero-byte data input is distinct from an absent proof/statement/review.
        empty_data = self.root / "empty-instance.dat"; empty_data.write_bytes(b"")
        checks = load_json(self.paths.checks)
        checks["checks"][0]["inputs"].append({"path": empty_data.name, "sha256": sha256_file(empty_data)})
        atomic_write_json(self.paths.checks, checks)
        check_project(self.paths, run_checks=True, prospective_edge="EDGE-TARGET")
        apply(self.paths, prepare(self.paths, "EDGE-TARGET"))
        self.assertIn("CLAIM-TARGET", reachable_claims(load_json(self.paths.graph)))
