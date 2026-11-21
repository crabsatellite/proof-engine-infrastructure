from __future__ import annotations

import sys
import subprocess
import json
import socket
import tempfile
import threading
import time
import unittest
from pathlib import Path
from unittest.mock import patch

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "src"))

from proof_engine.errors import LockError
from proof_engine import io as io_module
from proof_engine.io import _process_is_alive, registry_lock


class RegistryLockTest(unittest.TestCase):
    def test_process_liveness_distinguishes_live_and_exited_process(self) -> None:
        child = subprocess.Popen(
            [sys.executable, "-c", "import time; time.sleep(5)"],
            stdin=subprocess.DEVNULL,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )
        try:
            self.assertTrue(_process_is_alive(child.pid))
        finally:
            child.terminate()
            child.wait(timeout=5)
        self.assertFalse(_process_is_alive(child.pid))

    def test_waits_for_short_live_owner(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-lock-") as raw:
            path = Path(raw) / "registry.lock.json"
            acquired = threading.Event()

            def owner() -> None:
                with registry_lock(path):
                    acquired.set()
                    time.sleep(0.15)

            thread = threading.Thread(target=owner)
            thread.start()
            self.assertTrue(acquired.wait(timeout=1))
            started = time.monotonic()
            with registry_lock(
                path, wait_timeout_seconds=1, poll_interval_seconds=0.01
            ):
                pass
            thread.join(timeout=1)
            self.assertFalse(thread.is_alive())
            self.assertGreaterEqual(time.monotonic() - started, 0.1)

    def test_waiters_acquire_in_fifo_ticket_order(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-lock-") as raw:
            path = Path(raw) / "registry.lock.json"
            order: list[int] = []

            def waiter(index: int) -> None:
                with registry_lock(
                    path, wait_timeout_seconds=2, poll_interval_seconds=0.01
                ):
                    order.append(index)
                    time.sleep(0.03)

            with registry_lock(path):
                first = threading.Thread(target=waiter, args=(1,))
                first.start()
                deadline = time.monotonic() + 1
                while len(list(path.parent.glob(f"{path.name}.queue-*"))) < 1:
                    self.assertLess(time.monotonic(), deadline)
                    time.sleep(0.005)
                second = threading.Thread(target=waiter, args=(2,))
                second.start()
                deadline = time.monotonic() + 1
                while len(list(path.parent.glob(f"{path.name}.queue-*"))) < 2:
                    self.assertLess(time.monotonic(), deadline)
                    time.sleep(0.005)

            first.join(timeout=2)
            second.join(timeout=2)
            self.assertFalse(first.is_alive())
            self.assertFalse(second.is_alive())
            self.assertEqual(order, [1, 2])

    def test_stale_ticket_transient_unlink_denial_retries_without_crashing(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-lock-") as raw:
            path = Path(raw) / "registry.lock.json"
            stale = path.with_name(f"{path.name}.queue-00000000000000000000-dead")
            stale.write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "token": "dead-owner",
                        "pid": -1,
                        "host": socket.gethostname(),
                        "created_at": "2000-01-01T00:00:00+00:00",
                        "created_epoch": 0,
                    }
                ),
                encoding="utf-8",
            )
            original_unlink = Path.unlink
            denied = False

            def transient_unlink(target: Path, *args, **kwargs):
                nonlocal denied
                if ".stale-" in target.name and not denied:
                    denied = True
                    raise PermissionError("sharing violation")
                return original_unlink(target, *args, **kwargs)

            with patch.object(Path, "unlink", new=transient_unlink):
                with registry_lock(
                    path,
                    wait_timeout_seconds=1,
                    poll_interval_seconds=0.01,
                ):
                    self.assertTrue(path.is_file())
            self.assertTrue(denied)
            self.assertFalse(list(path.parent.glob(f"{path.name}.queue-*")))

    def test_fails_after_bounded_wait_for_live_owner(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-lock-") as raw:
            path = Path(raw) / "registry.lock.json"
            with registry_lock(path):
                started = time.monotonic()
                with self.assertRaisesRegex(LockError, "after waiting"):
                    with registry_lock(
                        path,
                        wait_timeout_seconds=0.05,
                        poll_interval_seconds=0.01,
                    ):
                        pass
                self.assertGreaterEqual(time.monotonic() - started, 0.04)

    def test_immediately_reclaims_same_host_lock_from_exited_owner(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-lock-") as raw:
            path = Path(raw) / "registry.lock.json"
            child = subprocess.Popen(
                [sys.executable, "-c", "pass"],
                stdin=subprocess.DEVNULL,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
            )
            child.wait(timeout=5)
            path.write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "token": "dead-owner",
                        "pid": child.pid,
                        "host": socket.gethostname(),
                        "created_at": "2099-01-01T00:00:00+00:00",
                        "created_epoch": time.time(),
                    }
                ),
                encoding="utf-8",
            )
            started = time.monotonic()
            with registry_lock(
                path,
                stale_after_seconds=3600,
                wait_timeout_seconds=1,
                poll_interval_seconds=0.01,
            ):
                pass
            self.assertLess(time.monotonic() - started, 0.5)

    def test_malformed_lock_stays_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-lock-") as raw:
            path = Path(raw) / "registry.lock.json"
            path.write_text("not-json", encoding="utf-8")
            with self.assertRaisesRegex(LockError, "after waiting"):
                with registry_lock(
                    path,
                    wait_timeout_seconds=0.05,
                    poll_interval_seconds=0.01,
                ):
                    pass

    def test_transient_permission_error_reading_live_lock_retries(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-lock-") as raw:
            path = Path(raw) / "registry.lock.json"
            path.write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "token": "live-owner",
                        "pid": 1,
                        "host": "other-host",
                        "created_at": "2099-01-01T00:00:00+00:00",
                        "created_epoch": time.time(),
                    }
                ),
                encoding="utf-8",
            )
            original_load_json = io_module.load_json
            attempts = 0

            def transient_load_json(target: Path):
                nonlocal attempts
                attempts += 1
                if attempts == 1:
                    raise PermissionError("sharing violation")
                return original_load_json(target)

            def release_owner() -> None:
                time.sleep(0.05)
                path.unlink(missing_ok=True)

            thread = threading.Thread(target=release_owner)
            thread.start()
            with patch.object(io_module, "load_json", side_effect=transient_load_json):
                with registry_lock(
                    path,
                    wait_timeout_seconds=1,
                    poll_interval_seconds=0.01,
                ):
                    pass
            thread.join(timeout=1)
            self.assertFalse(thread.is_alive())
            self.assertGreaterEqual(attempts, 2)


if __name__ == "__main__":
    unittest.main()
