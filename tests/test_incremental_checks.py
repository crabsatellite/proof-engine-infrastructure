from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import time
import unittest
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from pathlib import Path
from unittest.mock import patch

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "src"))

from proof_engine.errors import ValidationError
from proof_engine.gates import CheckReceipt
from proof_engine.incremental_checks import (
    run_registered_check_incremental,
    run_registered_checks_incremental,
)
from proof_engine.installer import install_project
from proof_engine.io import atomic_write_json, load_json, sha256_file
from proof_engine.paths import ProjectPaths


COUNTER_PROGRAM = """
import pathlib
import sys
import time

counter = pathlib.Path(sys.argv[1])
time.sleep(float(sys.argv[2]))
value = int(counter.read_text(encoding="utf-8")) if counter.exists() else 0
counter.write_text(str(value + 1), encoding="utf-8")
print("CHECK-PASS")
"""

CONCURRENCY_PROGRAM = """
import json
import os
import pathlib
import sys
import time

state_path = pathlib.Path(sys.argv[1])
lock_path = pathlib.Path(sys.argv[2])

def update(delta):
    while True:
        try:
            os.mkdir(lock_path)
            break
        except FileExistsError:
            time.sleep(0.01)
    try:
        if state_path.exists():
            state = json.loads(state_path.read_text(encoding="utf-8"))
        else:
            state = {"active": 0, "peak": 0}
        state["active"] += delta
        state["peak"] = max(state["peak"], state["active"])
        state_path.write_text(json.dumps(state), encoding="utf-8")
    finally:
        os.rmdir(lock_path)

update(1)
try:
    time.sleep(float(sys.argv[3]))
finally:
    update(-1)
print("CHECK-PASS")
"""

FAILURE_PROGRAM = """
import pathlib
import sys
import time

counter = pathlib.Path(sys.argv[1])
time.sleep(0.25)
value = int(counter.read_text(encoding="utf-8")) if counter.exists() else 0
counter.write_text(str(value + 1), encoding="utf-8")
raise SystemExit(7)
"""


class IncrementalChecksTest(unittest.TestCase):
    def setUp(self) -> None:
        self.temp = tempfile.TemporaryDirectory(prefix="proof-engine-incremental-")
        self.root = Path(self.temp.name)
        install_project(self.root, project_id="incremental-test")
        self.paths = ProjectPaths.discover(self.root)
        self.input = self.root / "input.txt"
        self.input.write_text("version one\n", encoding="utf-8")

    def tearDown(self) -> None:
        self.temp.cleanup()

    def _register(self, check_id: str, counter: Path, *, delay: float = 0.0) -> None:
        self._register_command(
            check_id,
            [
                sys.executable,
                "-c",
                COUNTER_PROGRAM,
                str(counter),
                str(delay),
            ],
        )

    def _register_command(self, check_id: str, command: list[str]) -> None:
        payload = load_json(self.paths.checks)
        payload["checks"].append(
            {
                "id": check_id,
                "kind": "script",
                "command": command,
                "cwd": ".",
                "inputs": [
                    {
                        "path": "input.txt",
                        "sha256": sha256_file(self.input),
                        "forbidden_tokens": [],
                    }
                ],
                "assumptions": [],
                "required_exit_code": 0,
                "required_stdout_regex": "CHECK-PASS",
                "timeout_seconds": 30,
            }
        )
        atomic_write_json(self.paths.checks, payload)

    def _refresh_input_hash(self, check_id: str) -> None:
        payload = load_json(self.paths.checks)
        for check in payload["checks"]:
            if check["id"] == check_id:
                check["inputs"][0]["sha256"] = sha256_file(self.input)
                break
        atomic_write_json(self.paths.checks, payload)

    def test_unchanged_success_is_reused_and_input_change_reexecutes(self) -> None:
        counter = self.root / "counter.txt"
        self._register("CHECK-CACHE", counter)

        first = run_registered_check_incremental(self.paths, "CHECK-CACHE")
        second = run_registered_check_incremental(self.paths, "CHECK-CACHE")
        self.assertEqual(first.disposition, "executed")
        self.assertEqual(second.disposition, "cache-hit")
        self.assertEqual(counter.read_text(encoding="utf-8"), "1")

        self.input.write_text("version two\n", encoding="utf-8")
        self._refresh_input_hash("CHECK-CACHE")
        third = run_registered_check_incremental(self.paths, "CHECK-CACHE")
        self.assertEqual(third.disposition, "executed")
        self.assertNotEqual(first.cache_key, third.cache_key)
        self.assertEqual(counter.read_text(encoding="utf-8"), "2")

    def test_corrupted_cache_receipt_is_ignored_and_reexecuted(self) -> None:
        counter = self.root / "corrupt-counter.txt"
        self._register("CHECK-CORRUPT", counter)
        first = run_registered_check_incremental(self.paths, "CHECK-CORRUPT")
        self.assertEqual(first.disposition, "executed")
        receipts = list(
            (self.paths.engine_dir / "cache" / "registered-checks-v1" / "receipts").glob(
                "*.json"
            )
        )
        self.assertEqual(len(receipts), 1)
        payload = load_json(receipts[0])
        payload["receipt"]["exit_code"] = True
        atomic_write_json(receipts[0], payload)

        second = run_registered_check_incremental(self.paths, "CHECK-CORRUPT")
        self.assertEqual(second.disposition, "executed")
        self.assertEqual(counter.read_text(encoding="utf-8"), "2")

    def test_fresh_concurrent_requests_execute_once(self) -> None:
        counter = self.root / "single-flight-counter.txt"
        self._register("CHECK-SINGLE-FLIGHT", counter, delay=0.25)
        threshold = time.time_ns()
        child = """
import json
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(sys.argv[1]) / ".proof-engine" / "runtime"))
from proof_engine.incremental_checks import run_registered_check_incremental
from proof_engine.paths import ProjectPaths

paths = ProjectPaths.discover(pathlib.Path(sys.argv[1]))
result = run_registered_check_incremental(
    paths,
    "CHECK-SINGLE-FLIGHT",
    fresh_after_unix_ns=int(sys.argv[2]),
)
print(json.dumps({"disposition": result.disposition}))
"""
        processes = [
            subprocess.Popen(
                [sys.executable, "-c", child, str(self.root), str(threshold)],
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
            for _ in range(2)
        ]
        results = []
        for process in processes:
            stdout, stderr = process.communicate(timeout=30)
            self.assertEqual(process.returncode, 0, stderr)
            results.append(json.loads(stdout))
        self.assertEqual(
            sorted(result["disposition"] for result in results),
            ["executed", "single-flight-reuse"],
        )
        self.assertEqual(counter.read_text(encoding="utf-8"), "1")

    def test_prepared_timestamp_reuses_only_post_prepare_checkpoint(self) -> None:
        counter = self.root / "prepared-counter.txt"
        self._register("CHECK-PREPARED", counter)
        prepared_before_first = time.time_ns()
        first = run_registered_checks_incremental(
            self.paths,
            ["CHECK-PREPARED"],
            fresh_after_unix_ns=prepared_before_first,
            jobs=1,
        )
        self.assertFalse(first.failures)
        self.assertEqual(first.results[0].disposition, "executed")

        retry_same_prepared = run_registered_checks_incremental(
            self.paths,
            ["CHECK-PREPARED"],
            fresh_after_unix_ns=prepared_before_first,
            jobs=1,
        )
        self.assertFalse(retry_same_prepared.failures)
        self.assertEqual(retry_same_prepared.results[0].disposition, "single-flight-reuse")
        self.assertEqual(counter.read_text(encoding="utf-8"), "1")

        prepared_after_first = time.time_ns()
        newer_transition = run_registered_checks_incremental(
            self.paths,
            ["CHECK-PREPARED"],
            fresh_after_unix_ns=prepared_after_first,
            jobs=1,
        )
        self.assertFalse(newer_transition.failures)
        self.assertEqual(newer_transition.results[0].disposition, "executed")
        self.assertEqual(counter.read_text(encoding="utf-8"), "2")

    def test_fresh_modes_are_mutually_exclusive(self) -> None:
        counter = self.root / "fresh-mode-counter.txt"
        self._register("CHECK-FRESH-MODES", counter)
        with self.assertRaisesRegex(ValidationError, "mutually exclusive"):
            run_registered_checks_incremental(
                self.paths,
                ["CHECK-FRESH-MODES"],
                fresh=True,
                fresh_after_unix_ns=time.time_ns(),
            )

    def test_local_jobs_one_does_not_reduce_cross_process_slot_count(self) -> None:
        counters = [self.root / "slot-a.txt", self.root / "slot-b.txt"]
        check_ids = ["CHECK-SLOT-A", "CHECK-SLOT-B"]
        for check_id, counter in zip(check_ids, counters, strict=True):
            self._register(check_id, counter)
        observed_slot_counts: list[int] = []

        @contextmanager
        def fake_slot(cache_root: Path, *, slot_count: int, timeout_seconds: int):
            del cache_root, timeout_seconds
            observed_slot_counts.append(slot_count)
            yield 0

        def fake_run(root: Path, check_id: str, item: dict, *, paths: ProjectPaths):
            del root, paths
            return CheckReceipt(
                check_id=check_id,
                command=list(item["command"]),
                cwd=".",
                started_at="start",
                finished_at="finish",
                exit_code=0,
                stdout_sha256="0" * 64,
                stderr_sha256="0" * 64,
                stdout_tail="CHECK-PASS",
                stderr_tail="",
            )

        with patch("proof_engine.incremental_checks._resource_slot", fake_slot), patch(
            "proof_engine.incremental_checks._run_check", fake_run
        ):
            with ThreadPoolExecutor(max_workers=2) as executor:
                batches = list(
                    executor.map(
                        lambda check_id: run_registered_checks_incremental(
                            self.paths, [check_id], jobs=1
                        ),
                        check_ids,
                    )
                )
        self.assertTrue(all(not batch.failures for batch in batches))
        self.assertEqual(sorted(observed_slot_counts), [2, 2])

    def test_cross_process_resource_slots_enforce_configured_cap(self) -> None:
        state = self.root / "concurrency.json"
        lock = self.root / "concurrency-lock"
        check_ids = ["CHECK-CAP-A", "CHECK-CAP-B", "CHECK-CAP-C"]
        for check_id in check_ids:
            self._register_command(
                check_id,
                [
                    sys.executable,
                    "-c",
                    CONCURRENCY_PROGRAM,
                    str(state),
                    str(lock),
                    "0.75",
                ],
            )
        child = """
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(sys.argv[1]) / ".proof-engine" / "runtime"))
from proof_engine.incremental_checks import run_registered_checks_incremental
from proof_engine.paths import ProjectPaths

paths = ProjectPaths.discover(pathlib.Path(sys.argv[1]))
batch = run_registered_checks_incremental(paths, [sys.argv[2]], jobs=1)
if batch.failures:
    raise SystemExit(batch.failures[0]["reason"])
"""
        processes = [
            subprocess.Popen(
                [sys.executable, "-c", child, str(self.root), check_id],
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
            for check_id in check_ids
        ]
        for process in processes:
            _, stderr = process.communicate(timeout=30)
            self.assertEqual(process.returncode, 0, stderr)
        observed = json.loads(state.read_text(encoding="utf-8"))
        self.assertEqual(observed, {"active": 0, "peak": 2})

    def test_concurrent_failure_is_shared_but_later_request_retries(self) -> None:
        counter = self.root / "failure-counter.txt"
        self._register_command(
            "CHECK-FAILURE",
            [sys.executable, "-c", FAILURE_PROGRAM, str(counter)],
        )
        child = """
import json
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(sys.argv[1]) / ".proof-engine" / "runtime"))
from proof_engine.incremental_checks import run_registered_checks_incremental
from proof_engine.paths import ProjectPaths

paths = ProjectPaths.discover(pathlib.Path(sys.argv[1]))
batch = run_registered_checks_incremental(paths, ["CHECK-FAILURE"], jobs=1)
print(json.dumps(batch.failures))
"""
        processes = [
            subprocess.Popen(
                [sys.executable, "-c", child, str(self.root)],
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
            for _ in range(2)
        ]
        reasons = []
        for process in processes:
            stdout, stderr = process.communicate(timeout=30)
            self.assertEqual(process.returncode, 0, stderr)
            failures = json.loads(stdout)
            self.assertEqual(len(failures), 1)
            reasons.append(failures[0]["reason"])
        self.assertEqual(counter.read_text(encoding="utf-8"), "1")
        self.assertEqual(sum("reused a concurrent failure" in row for row in reasons), 1)

        later = run_registered_checks_incremental(self.paths, ["CHECK-FAILURE"], jobs=1)
        self.assertEqual(len(later.failures), 1)
        self.assertNotIn("reused a concurrent failure", later.failures[0]["reason"])
        self.assertEqual(counter.read_text(encoding="utf-8"), "2")

    def test_requested_workers_above_policy_cap_fail_closed(self) -> None:
        self._register("CHECK-JOBS", self.root / "jobs.txt")
        with self.assertRaisesRegex(ValidationError, "exceed the configured"):
            run_registered_checks_incremental(self.paths, ["CHECK-JOBS"], jobs=3)


if __name__ == "__main__":
    unittest.main()
