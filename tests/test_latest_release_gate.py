from __future__ import annotations

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "src"))

from proof_engine.errors import ValidationError
from proof_engine.cli import main
from proof_engine.installer import install_project, require_latest_release
from proof_engine.io import atomic_write_json, load_json
from proof_engine.version import __version__


def install_fixture(root: Path, *, project_id: str, update_policy: str) -> None:
    install_project(root, project_id=project_id)
    config_path = root / ".proof-engine" / "config.json"
    config = load_json(config_path)
    config["engine"]["update_policy"] = update_policy
    atomic_write_json(config_path, config)


class LatestReleaseGateTest(unittest.TestCase):
    def test_matching_latest_release_passes(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-latest-") as raw:
            root = Path(raw)
            install_fixture(root, project_id="latest-test", update_policy="latest")
            completed = subprocess.CompletedProcess([], 0, f"v{__version__}\n", "")
            with patch("proof_engine.installer.subprocess.run", return_value=completed) as query:
                self.assertEqual(require_latest_release(root), f"v{__version__}")
                query.assert_called_once()

    def test_pinned_runtime_never_queries_remote(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-pinned-") as raw:
            root = Path(raw)
            install_fixture(root, project_id="pinned-test", update_policy="pinned")
            with patch("proof_engine.installer.subprocess.run", side_effect=AssertionError("unexpected remote query")) as query:
                self.assertEqual(require_latest_release(root), f"v{__version__}")
                query.assert_not_called()

    def test_stale_runtime_fails_with_update_instruction(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-stale-") as raw:
            root = Path(raw)
            install_fixture(root, project_id="stale-test", update_policy="latest")
            completed = subprocess.CompletedProcess([], 0, "v999.0.0\n", "")
            with patch("proof_engine.installer.subprocess.run", return_value=completed):
                with self.assertRaisesRegex(ValidationError, r"proof-engine\.ps1 update"):
                    require_latest_release(root)

    def test_remote_query_failure_blocks_build_gate(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-offline-") as raw:
            root = Path(raw)
            install_fixture(root, project_id="offline-test", update_policy="latest")
            completed = subprocess.CompletedProcess([], 1, "", "authentication failed")
            with patch("proof_engine.installer.subprocess.run", return_value=completed):
                with self.assertRaisesRegex(ValidationError, "build is blocked"):
                    require_latest_release(root)

    def test_install_record_must_match_loaded_runtime(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-mismatch-") as raw:
            root = Path(raw)
            install_project(root, project_id="mismatch-test")
            install_path = root / ".proof-engine" / "install.json"
            install = load_json(install_path)
            install["version"] = "1.4.1"
            atomic_write_json(install_path, install)
            with self.assertRaisesRegex(ValidationError, "inconsistent installation"):
                require_latest_release(root)

    def test_cli_build_checks_release_before_local_project_gates(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-build-order-") as raw:
            root = Path(raw)
            install_project(root, project_id="build-order-test")
            with patch(
                "proof_engine.cli.require_latest_release",
                side_effect=ValidationError("stale runtime"),
            ), patch("proof_engine.cli.check_project") as project_gate:
                self.assertEqual(main(["--project", str(root), "build"]), 2)
                project_gate.assert_not_called()


if __name__ == "__main__":
    unittest.main()
