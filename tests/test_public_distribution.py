from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
import json
import os
import tempfile
import unittest
from subprocess import CompletedProcess
from unittest.mock import patch

from proof_engine.distribution import source_files
from proof_engine.errors import ValidationError
from proof_engine.installer import install_project, require_latest_release
from proof_engine.cli import main
from proof_engine.personal_config import load_profile


class PublicDistributionTest(unittest.TestCase):
    def test_default_profile_is_empty_and_explicit_invalid_profile_fails(self):
        with patch.dict(os.environ, {"PROOF_ENGINE_CONFIG": ""}):
            self.assertEqual(load_profile(), {})
        with tempfile.TemporaryDirectory() as raw:
            path = Path(raw) / "profile.json"; path.write_text('{"schema_version":2}')
            with patch.dict(os.environ, {"PROOF_ENGINE_CONFIG": str(path)}):
                with self.assertRaises(ValidationError): load_profile()
            path.write_text('{"schema_version":1,"release":{"update_policy":"lates"}}')
            with patch.dict(os.environ, {"PROOF_ENGINE_CONFIG": str(path)}):
                with self.assertRaises(ValidationError): load_profile()
                with self.assertRaises(ValidationError): install_project(Path(raw)/"project")
                self.assertFalse((Path(raw)/"project/.proof-engine/install.json").exists())

    def test_local_profile_restores_release_preference(self):
        with tempfile.TemporaryDirectory() as raw:
            root=Path(raw); profile=root/"profile.json"
            profile.write_text(json.dumps({"schema_version":1,"release":{"update_policy":"latest"}}))
            with patch.dict(os.environ, {"PROOF_ENGINE_CONFIG":str(profile)}):
                install_project(root/"project", project_id="synthetic")
            config=json.loads((root/"project/.proof-engine/config.json").read_text())
            self.assertEqual(config["engine"]["update_policy"],"latest")

    def test_pinned_runtime_is_offline_and_detects_managed_drift(self):
        with tempfile.TemporaryDirectory() as raw, patch.dict(os.environ, {"PROOF_ENGINE_CONFIG":""}):
            root=Path(raw);install_project(root,project_id="synthetic")
            with patch("proof_engine.installer.subprocess.run",side_effect=AssertionError("No network")):
                require_latest_release(root)
                (root/".proof-engine/LICENSE").write_text("drift")
                with self.assertRaisesRegex(ValidationError,"drifted"):require_latest_release(root)

    def test_project_policy_overrides_private_latest_preference(self):
        with tempfile.TemporaryDirectory() as raw:
            root=Path(raw);profile=root/"profile.json"
            profile.write_text(json.dumps({"schema_version":1,"release":{"update_policy":"latest"}}))
            with patch.dict(os.environ,{"PROOF_ENGINE_CONFIG":str(profile)}):
                target=root/"project";record=install_project(target,project_id="synthetic")
                response=CompletedProcess([],0,f"v{record['version']}\n","")
                with patch("proof_engine.installer.subprocess.run",return_value=response) as remote:
                    require_latest_release(target);remote.assert_called_once()
                config_path=target/".proof-engine/config.json";config=json.loads(config_path.read_text())
                config["engine"]["update_policy"]="pinned";config_path.write_text(json.dumps(config))
                with patch("proof_engine.installer.subprocess.run",side_effect=AssertionError("No remote")):
                    require_latest_release(target)

    def test_curated_source_excludes_private_capture_and_git_history(self):
        root=Path(__file__).resolve().parents[1]
        names={p.relative_to(root).as_posix() for p in source_files(root)}
        self.assertIn("LICENSE",names)
        self.assertNotIn("provenance/retained-gap-v1.json",names)
        self.assertFalse(any(x.startswith(".git/") for x in names))
        self.assertFalse(any(".proof-engine" in Path(x).parts for x in names))
        self.assertFalse(any(x.startswith("examples/") and not x.endswith("README.md") for x in names))

    def test_installed_cli_initializes_current_runtime_without_project_discovery(self):
        from proof_engine.version import __version__
        with tempfile.TemporaryDirectory() as raw, patch.dict(os.environ, {"PROOF_ENGINE_CONFIG":""}):
            target = Path(raw) / "project"
            self.assertEqual(main(["install", "--target", str(target), "--project-id", "synthetic"]), 0)
            record = json.loads((target / ".proof-engine/install.json").read_text())
            self.assertEqual(record["version"], __version__)
            self.assertEqual(main(["--project", str(target), "check"]), 0)
            self.assertEqual(main(["--project", str(target), "status"]), 0)


if __name__ == "__main__":unittest.main()
