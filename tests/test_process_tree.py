from __future__ import annotations

import os
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from pathlib import Path

_SOURCE_ROOT = Path(__file__).resolve().parents[1] / "src"
if str(_SOURCE_ROOT) not in sys.path:
    sys.path.insert(0, str(_SOURCE_ROOT))

from proof_engine.process_tree import run_process_tree


class ProcessTreeTest(unittest.TestCase):
    @staticmethod
    def _wait_for_path(path: Path, *, timeout: float = 5) -> None:
        deadline = time.monotonic() + timeout
        while time.monotonic() < deadline and not path.exists():
            time.sleep(0.025)

    @staticmethod
    def _hidden_popen(args: list[str]) -> subprocess.Popen[bytes]:
        env = os.environ.copy()
        existing_pythonpath = env.get("PYTHONPATH")
        env["PYTHONPATH"] = (
            str(_SOURCE_ROOT)
            if not existing_pythonpath
            else os.pathsep.join((str(_SOURCE_ROOT), existing_pythonpath))
        )
        return subprocess.Popen(
            args,
            env=env,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            creationflags=subprocess.CREATE_NO_WINDOW,
        )

    @staticmethod
    def _kill_tree(pid: int) -> None:
        subprocess.run(
            ["taskkill", "/PID", str(pid), "/T", "/F"],
            stdin=subprocess.DEVNULL,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            check=False,
            creationflags=subprocess.CREATE_NO_WINDOW,
        )

    def test_captures_normal_completion(self) -> None:
        existing_threads = set(threading.enumerate())
        completed = run_process_tree(
            [sys.executable, "-c", "print('ok')"],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            timeout=5,
        )
        self.assertEqual(completed.returncode, 0)
        self.assertEqual(completed.stdout.decode().strip(), "ok")
        leaked_watchers = [
            thread
            for thread in threading.enumerate()
            if thread not in existing_threads
            and thread.name.startswith("proof-engine-parent-watch-")
            and thread.is_alive()
        ]
        self.assertEqual(leaked_watchers, [])

    def test_rejects_invalid_job_memory_limit(self) -> None:
        with self.assertRaises(ValueError):
            run_process_tree(
                [sys.executable, "-c", "pass"],
                stdin=subprocess.DEVNULL,
                job_memory_limit_bytes=0,
            )

    @unittest.skipUnless(os.name == "nt", "Windows Job Object behavior")
    def test_job_memory_limit_bounds_complete_tree(self) -> None:
        completed = run_process_tree(
            [
                sys.executable,
                "-c",
                "blocks=[]\nwhile True: blocks.append(bytearray(8 * 1024 * 1024))",
            ],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            timeout=10,
            job_memory_limit_bytes=128 * 1024 * 1024,
        )
        self.assertNotEqual(completed.returncode, 0)

    @unittest.skipUnless(os.name == "nt", "Windows Job Object behavior")
    def test_timeout_kills_descendant_tree(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            sentinel = Path(directory) / "descendant-survived.txt"
            child = (
                "import pathlib,sys,time; time.sleep(1); "
                "pathlib.Path(sys.argv[1]).write_text('survived', encoding='utf-8')"
            )
            parent = (
                "import subprocess,sys,time; "
                "subprocess.Popen([sys.executable,'-c',sys.argv[1],sys.argv[2]],"
                "stdin=subprocess.DEVNULL,stdout=subprocess.DEVNULL,"
                "stderr=subprocess.DEVNULL,creationflags=subprocess.CREATE_NO_WINDOW); "
                "time.sleep(10)"
            )
            with self.assertRaises(subprocess.TimeoutExpired):
                run_process_tree(
                    [sys.executable, "-c", parent, child, str(sentinel)],
                    stdin=subprocess.DEVNULL,
                    capture_output=True,
                    timeout=0.25,
                )
            time.sleep(1.25)
            self.assertFalse(sentinel.exists())

    @unittest.skipUnless(os.name == "nt", "Windows parent-exit behavior")
    def test_parent_exit_before_launch_blocks_descendant_start(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            sentinel = root / "descendant-survived.txt"
            ready = root / "runner-ready.txt"
            go = root / "controller-exited.txt"
            outcome = root / "runner-outcome.txt"
            runner_pid_file = root / "runner.pid"
            child = (
                "import pathlib,sys; "
                "pathlib.Path(sys.argv[1]).write_text('started', encoding='utf-8')"
            )
            runner = (
                "import pathlib,subprocess,sys,time; "
                "from proof_engine.errors import ValidationError; "
                "from proof_engine.process_tree import run_process_tree; "
                "pathlib.Path(sys.argv[2]).write_text('ready', encoding='utf-8'); "
                "\nwhile not pathlib.Path(sys.argv[3]).exists(): time.sleep(0.01)\n"
                "try:\n"
                " run_process_tree([sys.executable,'-c',sys.argv[1],sys.argv[4]],"
                " stdin=subprocess.DEVNULL)\n"
                "except ValidationError as exc:\n"
                " pathlib.Path(sys.argv[5]).write_text('blocked: '+str(exc),"
                " encoding='utf-8')\n"
                "else:\n"
                " pathlib.Path(sys.argv[5]).write_text('launched', encoding='utf-8')"
            )
            parent = (
                "import pathlib,subprocess,sys,time; "
                "process=subprocess.Popen([sys.executable,'-c',sys.argv[1],"
                "sys.argv[2],sys.argv[3],sys.argv[4],sys.argv[5],sys.argv[6]],"
                "stdin=subprocess.DEVNULL,stdout=subprocess.DEVNULL,"
                "stderr=subprocess.DEVNULL,creationflags=subprocess.CREATE_NO_WINDOW); "
                "pathlib.Path(sys.argv[7]).write_text(str(process.pid), encoding='utf-8'); "
                "time.sleep(30)"
            )
            controller = self._hidden_popen(
                [
                    sys.executable,
                    "-c",
                    parent,
                    runner,
                    child,
                    str(ready),
                    str(go),
                    str(sentinel),
                    str(outcome),
                    str(runner_pid_file),
                ]
            )
            runner_pid: int | None = None
            try:
                self._wait_for_path(ready)
                self.assertTrue(ready.exists(), "managed runner did not start")
                self._wait_for_path(runner_pid_file)
                self.assertTrue(runner_pid_file.exists(), "runner PID was not recorded")
                runner_pid = int(runner_pid_file.read_text(encoding="utf-8"))
                controller.kill()
                controller.wait(timeout=5)
                go.write_text("continue", encoding="utf-8")
                self._wait_for_path(outcome)
                self.assertTrue(outcome.exists(), "managed runner did not report outcome")
                self.assertTrue(
                    outcome.read_text(encoding="utf-8").startswith("blocked: "),
                    outcome.read_text(encoding="utf-8"),
                )
                self.assertFalse(sentinel.exists())
            finally:
                if controller.poll() is None:
                    controller.kill()
                    controller.wait(timeout=5)
                if runner_pid is not None:
                    self._kill_tree(runner_pid)

    @unittest.skipUnless(os.name == "nt", "Windows parent-exit behavior")
    def test_parent_exit_kills_running_descendant_tree(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            sentinel = root / "descendant-survived.txt"
            ready = root / "managed-command-ready.txt"
            runner_pid_file = root / "runner.pid"
            child = (
                "import pathlib,sys,time; time.sleep(1); "
                "pathlib.Path(sys.argv[1]).write_text('survived', encoding='utf-8')"
            )
            managed = (
                "import pathlib,subprocess,sys,time; "
                "subprocess.Popen([sys.executable,'-c',sys.argv[1],sys.argv[2]],"
                "stdin=subprocess.DEVNULL,stdout=subprocess.DEVNULL,"
                "stderr=subprocess.DEVNULL,creationflags=subprocess.CREATE_NO_WINDOW); "
                "pathlib.Path(sys.argv[3]).write_text('ready', encoding='utf-8'); "
                "time.sleep(30)"
            )
            runner = (
                "import subprocess,sys; "
                "from proof_engine.process_tree import run_process_tree; "
                "run_process_tree([sys.executable,'-c',sys.argv[1],sys.argv[2],"
                "sys.argv[3],sys.argv[4]],stdin=subprocess.DEVNULL)"
            )
            parent = (
                "import pathlib,subprocess,sys,time; "
                "process=subprocess.Popen([sys.executable,'-c',sys.argv[1],"
                "sys.argv[2],sys.argv[3],sys.argv[4],sys.argv[5]],"
                "stdin=subprocess.DEVNULL,stdout=subprocess.DEVNULL,"
                "stderr=subprocess.DEVNULL,creationflags=subprocess.CREATE_NO_WINDOW); "
                "pathlib.Path(sys.argv[6]).write_text(str(process.pid), encoding='utf-8'); "
                "time.sleep(30)"
            )
            controller = self._hidden_popen(
                [
                    sys.executable,
                    "-c",
                    parent,
                    runner,
                    managed,
                    child,
                    str(sentinel),
                    str(ready),
                    str(runner_pid_file),
                ]
            )
            runner_pid: int | None = None
            try:
                self._wait_for_path(ready)
                self.assertTrue(ready.exists(), "managed command did not start")
                self._wait_for_path(runner_pid_file)
                self.assertTrue(runner_pid_file.exists(), "runner PID was not recorded")
                runner_pid = int(runner_pid_file.read_text(encoding="utf-8"))
                controller.kill()
                controller.wait(timeout=5)
                time.sleep(1.25)
                self.assertFalse(sentinel.exists())
            finally:
                if controller.poll() is None:
                    controller.kill()
                    controller.wait(timeout=5)
                if runner_pid is not None:
                    self._kill_tree(runner_pid)


if __name__ == "__main__":
    unittest.main()
