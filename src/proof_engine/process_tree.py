from __future__ import annotations

import ctypes
import os
import subprocess
import threading
from ctypes import wintypes
from pathlib import Path
from typing import Any, Callable, IO, Sequence

from .errors import ValidationError


_JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE = 0x00002000
_JOB_OBJECT_LIMIT_JOB_MEMORY = 0x00000200
_JOB_OBJECT_EXTENDED_LIMIT_INFORMATION = 9
_SYNCHRONIZE = 0x00100000
_WAIT_OBJECT_0 = 0x00000000
_WAIT_TIMEOUT = 0x00000102
_WAIT_INFINITE = 0xFFFFFFFF


class _JobObjectBasicLimitInformation(ctypes.Structure):
    _fields_ = [
        ("PerProcessUserTimeLimit", ctypes.c_longlong),
        ("PerJobUserTimeLimit", ctypes.c_longlong),
        ("LimitFlags", wintypes.DWORD),
        ("MinimumWorkingSetSize", ctypes.c_size_t),
        ("MaximumWorkingSetSize", ctypes.c_size_t),
        ("ActiveProcessLimit", wintypes.DWORD),
        ("Affinity", ctypes.c_size_t),
        ("PriorityClass", wintypes.DWORD),
        ("SchedulingClass", wintypes.DWORD),
    ]


class _IoCounters(ctypes.Structure):
    _fields_ = [
        ("ReadOperationCount", ctypes.c_ulonglong),
        ("WriteOperationCount", ctypes.c_ulonglong),
        ("OtherOperationCount", ctypes.c_ulonglong),
        ("ReadTransferCount", ctypes.c_ulonglong),
        ("WriteTransferCount", ctypes.c_ulonglong),
        ("OtherTransferCount", ctypes.c_ulonglong),
    ]


class _JobObjectExtendedLimitInformation(ctypes.Structure):
    _fields_ = [
        ("BasicLimitInformation", _JobObjectBasicLimitInformation),
        ("IoInfo", _IoCounters),
        ("ProcessMemoryLimit", ctypes.c_size_t),
        ("JobMemoryLimit", ctypes.c_size_t),
        ("PeakProcessMemoryUsed", ctypes.c_size_t),
        ("PeakJobMemoryUsed", ctypes.c_size_t),
    ]


def _windows_kill_on_close_job(*, memory_limit_bytes: int | None = None) -> int | None:
    if os.name != "nt":
        return None
    kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
    kernel32.CreateJobObjectW.argtypes = [ctypes.c_void_p, wintypes.LPCWSTR]
    kernel32.CreateJobObjectW.restype = wintypes.HANDLE
    kernel32.SetInformationJobObject.argtypes = [
        wintypes.HANDLE,
        ctypes.c_int,
        ctypes.c_void_p,
        wintypes.DWORD,
    ]
    kernel32.SetInformationJobObject.restype = wintypes.BOOL
    handle = kernel32.CreateJobObjectW(None, None)
    if not handle:
        return None
    information = _JobObjectExtendedLimitInformation()
    information.BasicLimitInformation.LimitFlags = (
        _JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE
    )
    if memory_limit_bytes is not None:
        information.BasicLimitInformation.LimitFlags |= _JOB_OBJECT_LIMIT_JOB_MEMORY
        information.JobMemoryLimit = memory_limit_bytes
    configured = kernel32.SetInformationJobObject(
        handle,
        _JOB_OBJECT_EXTENDED_LIMIT_INFORMATION,
        ctypes.byref(information),
        ctypes.sizeof(information),
    )
    if not configured:
        _close_windows_handle(int(handle))
        return None
    return int(handle)


def _assign_job(job_handle: int | None, process: subprocess.Popen[Any]) -> bool:
    if job_handle is None or os.name != "nt":
        return False
    kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
    kernel32.AssignProcessToJobObject.argtypes = [wintypes.HANDLE, wintypes.HANDLE]
    kernel32.AssignProcessToJobObject.restype = wintypes.BOOL
    return bool(
        kernel32.AssignProcessToJobObject(
            wintypes.HANDLE(job_handle),
            wintypes.HANDLE(int(process._handle)),  # type: ignore[attr-defined]
        )
    )


def _close_windows_handle(handle: int | None) -> None:
    if handle is None or os.name != "nt":
        return
    kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
    kernel32.CloseHandle.argtypes = [wintypes.HANDLE]
    kernel32.CloseHandle.restype = wintypes.BOOL
    kernel32.CloseHandle(wintypes.HANDLE(handle))


def _terminate_windows_job(job_handle: int | None) -> bool:
    if job_handle is None or os.name != "nt":
        return False
    kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
    kernel32.TerminateJobObject.argtypes = [wintypes.HANDLE, wintypes.UINT]
    kernel32.TerminateJobObject.restype = wintypes.BOOL
    return bool(
        kernel32.TerminateJobObject(wintypes.HANDLE(job_handle), wintypes.UINT(1))
    )


def _open_invoking_parent_handle() -> int | None:
    if os.name != "nt":
        return None
    kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
    kernel32.OpenProcess.argtypes = [wintypes.DWORD, wintypes.BOOL, wintypes.DWORD]
    kernel32.OpenProcess.restype = wintypes.HANDLE
    kernel32.WaitForSingleObject.argtypes = [wintypes.HANDLE, wintypes.DWORD]
    kernel32.WaitForSingleObject.restype = wintypes.DWORD
    parent_pid = os.getppid()
    parent_handle = kernel32.OpenProcess(_SYNCHRONIZE, False, parent_pid)
    if not parent_handle:
        error = ctypes.get_last_error()
        raise ValidationError(
            f"invoking parent process {parent_pid} cannot be monitored "
            f"(Windows error {error}); managed command was not started"
        )
    wait_result = kernel32.WaitForSingleObject(parent_handle, 0)
    if wait_result == _WAIT_OBJECT_0:
        _close_windows_handle(int(parent_handle))
        raise ValidationError(
            f"invoking parent process {parent_pid} already exited; "
            "managed command was not started"
        )
    if wait_result != _WAIT_TIMEOUT:
        error = ctypes.get_last_error()
        _close_windows_handle(int(parent_handle))
        raise ValidationError(
            f"invoking parent process {parent_pid} state could not be checked "
            f"(Windows error {error}); managed command was not started"
        )
    return int(parent_handle)


def _terminate_fallback_tree(process: subprocess.Popen[Any]) -> None:
    if process.poll() is not None:
        return
    if os.name == "nt":
        subprocess.run(
            ["taskkill", "/PID", str(process.pid), "/T", "/F"],
            stdin=subprocess.DEVNULL,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            check=False,
        )
    if process.poll() is None:
        process.kill()


def _watch_parent_exit(
    parent_handle: int | None,
    process: subprocess.Popen[Any],
    terminate_job: Callable[[], bool],
) -> threading.Thread | None:
    """End the managed command if the CLI's invoking shell disappears."""

    if parent_handle is None or os.name != "nt":
        return None
    kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
    kernel32.WaitForMultipleObjects.argtypes = [
        wintypes.DWORD,
        ctypes.POINTER(wintypes.HANDLE),
        wintypes.BOOL,
        wintypes.DWORD,
    ]
    kernel32.WaitForMultipleObjects.restype = wintypes.DWORD
    process_handle = int(process._handle)  # type: ignore[attr-defined]

    def monitor() -> None:
        handles = (wintypes.HANDLE * 2)(
            wintypes.HANDLE(parent_handle),
            wintypes.HANDLE(process_handle),
        )
        try:
            result = kernel32.WaitForMultipleObjects(
                2, handles, False, _WAIT_INFINITE
            )
        finally:
            _close_windows_handle(parent_handle)
        if result != _WAIT_OBJECT_0 + 1 and process.poll() is None:
            if not terminate_job():
                _terminate_fallback_tree(process)

    thread = threading.Thread(
        target=monitor,
        name=f"proof-engine-parent-watch-{process.pid}",
        daemon=True,
    )
    thread.start()
    return thread


def run_process_tree(
    args: Sequence[str],
    *,
    cwd: str | Path | None = None,
    env: dict[str, str] | None = None,
    stdin: int | IO[Any] | None = None,
    stdout: int | IO[Any] | None = None,
    stderr: int | IO[Any] | None = None,
    capture_output: bool = False,
    text: bool = False,
    encoding: str | None = None,
    errors: str | None = None,
    timeout: float | None = None,
    check: bool = False,
    shell: bool = False,
    job_memory_limit_bytes: int | None = None,
) -> subprocess.CompletedProcess[Any]:
    """Run a command whose complete Windows descendant tree dies with the runner.

    A kill-on-close Job Object covers both ordinary timeouts and abrupt loss of
    the Proof Engine wrapper.  When requested, its aggregate descendant memory
    limit is also fail-closed.  On platforms without Job Objects, timeout
    cleanup falls back to the normal process termination path.
    """

    if shell:
        raise ValueError(
            "run_process_tree requires an argv sequence and forbids shell execution"
        )
    if job_memory_limit_bytes is not None and (
        not isinstance(job_memory_limit_bytes, int)
        or isinstance(job_memory_limit_bytes, bool)
        or job_memory_limit_bytes <= 0
    ):
        raise ValueError("job_memory_limit_bytes must be a positive integer")
    if capture_output:
        if stdout is not None or stderr is not None:
            raise ValueError("stdout and stderr arguments may not be used with capture_output")
        stdout = subprocess.PIPE
        stderr = subprocess.PIPE
    parent_handle = _open_invoking_parent_handle()
    job_handle: int | None = None
    job_handle_lock = threading.Lock()
    process: subprocess.Popen[Any] | None = None
    parent_watch: threading.Thread | None = None

    def close_job() -> None:
        nonlocal job_handle
        with job_handle_lock:
            handle = job_handle
            job_handle = None
        _close_windows_handle(handle)

    def terminate_job() -> bool:
        with job_handle_lock:
            return _terminate_windows_job(job_handle)

    try:
        job_handle = _windows_kill_on_close_job(
            memory_limit_bytes=job_memory_limit_bytes
        )
        if (
            job_memory_limit_bytes is not None
            and os.name == "nt"
            and job_handle is None
        ):
            raise ValidationError("Windows Job Object memory cap could not be configured")
        process = subprocess.Popen(
            list(args),
            cwd=cwd,
            env=env,
            stdin=stdin,
            stdout=stdout,
            stderr=stderr,
            text=text,
            encoding=encoding,
            errors=errors,
            shell=shell,
        )
        assigned = _assign_job(job_handle, process)
        if job_handle is not None and not assigned:
            close_job()
            if job_memory_limit_bytes is not None and os.name == "nt":
                _terminate_fallback_tree(process)
                process.wait()
                raise ValidationError(
                    "formalization process could not be assigned to its 16GiB Job Object"
                )
        try:
            parent_watch = _watch_parent_exit(parent_handle, process, terminate_job)
        except BaseException:
            if job_handle is not None:
                close_job()
            else:
                _terminate_fallback_tree(process)
            process.wait()
            raise
        if parent_watch is not None:
            parent_handle = None
        try:
            output, error = process.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            if job_handle is not None:
                close_job()
            else:
                _terminate_fallback_tree(process)
            output, error = process.communicate()
            raise subprocess.TimeoutExpired(
                list(args), timeout, output=output, stderr=error
            )
    finally:
        close_job()
        _close_windows_handle(parent_handle)
        if parent_watch is not None:
            parent_watch.join()
    assert process is not None
    completed = subprocess.CompletedProcess(list(args), process.returncode, output, error)
    if check:
        completed.check_returncode()
    return completed
