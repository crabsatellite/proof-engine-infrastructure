"""Exercise installed code using nonempty synthetic control-plane fixtures.

No theorem is proved here. Optional local-profile runs pin only fixture projects
to this unpublished runtime; the real remote latest-release service is not tested.
"""
from pathlib import Path
import argparse
import contextlib
import importlib
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

REPO = Path(__file__).resolve().parents[1]
TESTS = [
    "tests.test_negative_evidence",
    "tests.test_positive_evidence",
    "tests.test_trust_defaults",
    "tests.test_cli.CliTest.test_cli_can_build_and_earn_complete_edge",
    *["tests.test_engine.EngineTest." + name for name in (
        "test_stale_transition_does_not_change_reachability",
        "test_reference_drift_fails_closed",
        "test_canonical_binding_source_drift_fails_closed",
        "test_claim_semantic_drift_invalidates_strength_and_scope",
        "test_runtime_update_makes_prepared_transition_stale",
        "test_runtime_update_refuses_local_managed_edits",
        "test_runtime_adoption_replaces_only_managed_files_and_records_hashes",
    )],
]


def exercise(package_path: Path) -> dict:
    sys.path.insert(0, str(package_path))
    import proof_engine
    assert Path(proof_engine.__file__).resolve().is_relative_to(package_path.resolve())
    sys.path.insert(0, str(REPO))
    cli_tests = importlib.import_module("tests.test_cli")
    engine_tests = importlib.import_module("tests.test_engine")
    from proof_engine.installer import install_project
    from proof_engine.personal_config import load_profile
    profile = load_profile()

    def install_fixture(*args, **kwargs):
        root = Path(args[0])
        config_path = root / ".proof-engine/config.json"
        expected = (json.loads(config_path.read_text(encoding="utf-8"))["engine"]["update_policy"]
                    if config_path.is_file() else load_profile().get("release", {}).get("update_policy", "pinned"))
        record = install_project(*args, **kwargs)
        config = json.loads(config_path.read_text(encoding="utf-8"))
        assert config["engine"]["update_policy"] == expected
        config["engine"]["update_policy"] = "pinned"
        config_path.write_text(json.dumps(config), encoding="utf-8")
        return record

    stream = io.StringIO()
    with patch.object(cli_tests, "install_project", install_fixture), patch.object(engine_tests, "install_project", install_fixture):
        with contextlib.redirect_stdout(stream), contextlib.redirect_stderr(stream):
            result = unittest.TextTestRunner(stream=stream, verbosity=1).run(
                unittest.defaultTestLoader.loadTestsFromNames(TESTS))
    if not result.wasSuccessful():
        raise RuntimeError(stream.getvalue())
    for name, module in list(sys.modules.items()):
        if name.startswith("proof_engine.") and getattr(module, "__file__", None):
            assert Path(module.__file__).resolve().is_relative_to(package_path.resolve()), name
    return {"tests": result.testsRun, "passed": True, "profile_loaded": bool(profile),
            "nonempty_lifecycle": True, "evidence_and_runtime_drift_rejected": True,
            "mathematical_truth_assessed": False, "remote_latest_assessed": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("wheel", type=Path, nargs="?")
    parser.add_argument("--exercise", type=Path)
    args = parser.parse_args()
    if args.exercise:
        print(json.dumps(exercise(args.exercise)))
        return
    if not args.wheel:
        parser.error("wheel is required")
    flags = subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0
    with tempfile.TemporaryDirectory(prefix="proof-engine-wheel-") as raw:
        stage = Path(raw)
        target = stage / "installed"
        def run(command):
            result = subprocess.run(command, cwd=stage, stdin=subprocess.DEVNULL,
                                    capture_output=True, text=True, encoding="utf-8",
                                    creationflags=flags)
            if result.returncode:
                raise RuntimeError(result.stdout + result.stderr)
            return result.stdout.strip()
        run([sys.executable, "-B", "-m", "pip", "install", "--no-index", "--no-deps", "--target", str(target), str(args.wheel.resolve())])
        env_code = "import sys;sys.path.insert(0,sys.argv[1]);from proof_engine.cli import main;raise SystemExit(main(sys.argv[2:]))"
        run([sys.executable, "-B", "-X", "utf8", "-c", env_code, str(target), "install", "--target", str(stage / "project")])
        config_path = stage / "project/.proof-engine/config.json"
        config = json.loads(config_path.read_text(encoding="utf-8"))
        config["engine"]["update_policy"] = "pinned"
        config_path.write_text(json.dumps(config), encoding="utf-8")
        for command in ("check", "status"):
            run([sys.executable, "-B", "-X", "utf8", "-c", env_code, str(target), "--project", str(stage / "project"), command])
        installed = json.loads(run([sys.executable, "-B", "-X", "utf8", str(Path(__file__).resolve()), "--exercise", str(target)]))
        source = json.loads(run([sys.executable, "-B", "-X", "utf8", str(Path(__file__).resolve()), "--exercise", str(REPO / "src")]))
        assert installed == source
        print(json.dumps({"installed_equals_source": True, **installed}))


if __name__ == "__main__":
    main()
