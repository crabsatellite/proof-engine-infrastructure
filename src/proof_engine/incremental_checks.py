from __future__ import annotations

import errno
import os
import platform
import shutil
import sys
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from contextlib import contextmanager
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Iterator

from .errors import ProofEngineError, ValidationError
from .gates import CheckReceipt, _run_check, validate_registered_check_contract
from .io import (
    atomic_write_json,
    load_json,
    project_relative,
    resolve_inside,
    sha256_file,
    sha256_json,
)
from .paths import ProjectPaths


CACHE_SCHEMA_VERSION = 1
DEFAULT_MAX_PARALLEL_CHECKS = 2
DEFAULT_LOCK_TIMEOUT_SECONDS = 7200
LOCK_POLL_SECONDS = 0.1
EXECUTION_ENVIRONMENT_KEYS = (
    "ELAN_HOME",
    "LAKE_HOME",
    "LEAN_PATH",
    "PATH",
    "PATHEXT",
    "PYTHONPATH",
)
RUNTIME_MODULES = {
    "build_resources.py",
    "compiler_hook.py",
    "errors.py",
    "gates.py",
    "incremental_checks.py",
    "io.py",
    "model.py",
    "paths.py",
    "process_tree.py",
}


@dataclass(frozen=True)
class IncrementalCheckResult:
    check_id: str
    disposition: str
    cache_key: str
    receipt: CheckReceipt

    def as_json(self) -> dict[str, Any]:
        return {
            "check_id": self.check_id,
            "disposition": self.disposition,
            "cache_key": self.cache_key,
            "receipt": self.receipt.as_json(),
        }


@dataclass
class IncrementalCheckBatch:
    results: list[IncrementalCheckResult] = field(default_factory=list)
    failures: list[dict[str, str]] = field(default_factory=list)


class _ByteLock:
    """One-byte advisory lock shared by processes on Windows and POSIX."""

    def __init__(self, path: Path):
        path.parent.mkdir(parents=True, exist_ok=True)
        self.path = path
        self.handle = path.open("a+b")
        self.handle.seek(0, os.SEEK_END)
        if self.handle.tell() == 0:
            self.handle.write(b"\0")
            self.handle.flush()
        self.acquired = False

    def try_acquire(self) -> bool:
        if self.acquired:
            return True
        self.handle.seek(0)
        try:
            if os.name == "nt":
                import msvcrt

                msvcrt.locking(self.handle.fileno(), msvcrt.LK_NBLCK, 1)
            else:
                import fcntl

                fcntl.flock(self.handle.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError as exc:
            if exc.errno in {errno.EACCES, errno.EAGAIN, errno.EDEADLK}:
                return False
            raise
        self.acquired = True
        return True

    def close(self) -> None:
        try:
            if self.acquired:
                self.handle.seek(0)
                if os.name == "nt":
                    import msvcrt

                    msvcrt.locking(self.handle.fileno(), msvcrt.LK_UNLCK, 1)
                else:
                    import fcntl

                    fcntl.flock(self.handle.fileno(), fcntl.LOCK_UN)
                self.acquired = False
        finally:
            self.handle.close()


@contextmanager
def _exclusive_lock(path: Path, *, timeout_seconds: int) -> Iterator[None]:
    lock = _ByteLock(path)
    deadline = time.monotonic() + timeout_seconds
    try:
        while not lock.try_acquire():
            if time.monotonic() >= deadline:
                raise ValidationError(f"timed out waiting for incremental check lock: {path}")
            time.sleep(LOCK_POLL_SECONDS)
        yield
    finally:
        lock.close()


@contextmanager
def _resource_slot(
    cache_root: Path,
    *,
    slot_count: int,
    timeout_seconds: int,
) -> Iterator[int]:
    deadline = time.monotonic() + timeout_seconds
    while True:
        for slot in range(slot_count):
            lock = _ByteLock(cache_root / "slots" / f"slot-{slot}.lock")
            try:
                acquired = lock.try_acquire()
            except BaseException:
                lock.close()
                raise
            if acquired:
                try:
                    yield slot
                finally:
                    lock.close()
                return
            lock.close()
        if time.monotonic() >= deadline:
            raise ValidationError("timed out waiting for an incremental check resource slot")
        time.sleep(LOCK_POLL_SECONDS)


def _positive_policy_integer(paths: ProjectPaths, name: str, default: int) -> int:
    policy = paths.config.get("policy", {})
    if not isinstance(policy, dict):
        raise ValidationError("config policy must be an object")
    value = policy.get(name, default)
    if not isinstance(value, int) or isinstance(value, bool) or value <= 0:
        raise ValidationError(f"config policy.{name} must be a positive integer")
    return value


def configured_max_parallel_checks(paths: ProjectPaths) -> int:
    return _positive_policy_integer(
        paths,
        "max_parallel_registered_checks",
        DEFAULT_MAX_PARALLEL_CHECKS,
    )


def _worker_count(paths: ProjectPaths, requested: int | None) -> int:
    configured = configured_max_parallel_checks(paths)
    if requested is None:
        return configured
    if not isinstance(requested, int) or isinstance(requested, bool) or requested <= 0:
        raise ValidationError("requested check jobs must be a positive integer")
    if requested > configured:
        raise ValidationError(
            f"requested check jobs {requested} exceed the configured cross-process cap "
            f"{configured}"
        )
    return requested


def _lock_timeout(paths: ProjectPaths) -> int:
    return _positive_policy_integer(
        paths,
        "registered_check_lock_timeout_seconds",
        DEFAULT_LOCK_TIMEOUT_SECONDS,
    )


def _cache_root(paths: ProjectPaths) -> Path:
    return paths.engine_dir / "cache" / "registered-checks-v1"


def _check_token(check_id: str) -> str:
    return sha256_json({"check_id": check_id})[:24]


def _runtime_sha256s() -> dict[str, str]:
    package = Path(__file__).resolve().parent
    return {
        name: sha256_file(package / name)
        for name in sorted(RUNTIME_MODULES)
    }


def _executable_fingerprint(paths: ProjectPaths, item: dict[str, Any]) -> dict[str, Any]:
    command = item.get("command", [])
    requested = command[0]
    cwd = resolve_inside(paths.root, item.get("cwd", "."), must_exist=True)
    requested_path = Path(requested)
    if requested_path.is_absolute() or requested_path.parent != Path("."):
        candidate = requested_path if requested_path.is_absolute() else cwd / requested_path
        resolved = candidate.resolve()
    else:
        found = shutil.which(requested)
        resolved = Path(found).resolve() if found is not None else None
    return {
        "requested": requested,
        "resolved": str(resolved) if resolved is not None else None,
        "sha256": sha256_file(resolved) if resolved is not None and resolved.is_file() else None,
    }


def _cache_key(
    paths: ProjectPaths,
    check_id: str,
    item: dict[str, Any],
) -> str:
    payload = {
        "schema_version": CACHE_SCHEMA_VERSION,
        "check_id": check_id,
        "check_sha256": sha256_json(item),
        "runtime_sha256s": _runtime_sha256s(),
        "execution_environment": {
            name: os.environ.get(name) for name in EXECUTION_ENVIRONMENT_KEYS
        },
        "executable": _executable_fingerprint(paths, item),
        "python": {
            "executable": str(Path(sys.executable).resolve()),
            "implementation": platform.python_implementation(),
            "version": platform.python_version(),
            "platform": platform.platform(),
        },
    }
    return sha256_json(payload)


def _cached_result(
    paths: ProjectPaths,
    *,
    cache_path: Path,
    check_id: str,
    item: dict[str, Any],
    cache_key: str,
    fresh_after_unix_ns: int | None,
) -> IncrementalCheckResult | None:
    if not cache_path.is_file():
        return None
    try:
        row = load_json(cache_path)
    except (OSError, UnicodeError, ValueError, ProofEngineError):
        return None
    if not isinstance(row, dict) or row.get("schema_version") != CACHE_SCHEMA_VERSION:
        return None
    if row.get("check_id") != check_id or row.get("cache_key") != cache_key:
        return None
    finished_unix_ns = row.get("finished_unix_ns")
    if not isinstance(finished_unix_ns, int) or isinstance(finished_unix_ns, bool):
        return None
    if fresh_after_unix_ns is not None and finished_unix_ns < fresh_after_unix_ns:
        return None
    receipt_payload = row.get("receipt")
    if row.get("receipt_sha256") != sha256_json(receipt_payload):
        return None
    try:
        receipt = CheckReceipt.from_json(receipt_payload)
    except ValidationError:
        return None
    expected_cwd = project_relative(
        paths.root,
        resolve_inside(paths.root, item.get("cwd", "."), must_exist=True),
    )
    if (
        receipt.check_id != check_id
        or receipt.command != item.get("command")
        or receipt.cwd != expected_cwd
        or receipt.exit_code != int(item.get("required_exit_code", 0))
    ):
        return None
    return IncrementalCheckResult(
        check_id=check_id,
        disposition=(
            "single-flight-reuse" if fresh_after_unix_ns is not None else "cache-hit"
        ),
        cache_key=cache_key,
        receipt=receipt,
    )


def _concurrent_cached_failure(
    *,
    failure_path: Path,
    check_id: str,
    cache_key: str,
    request_started_unix_ns: int,
) -> str | None:
    """Reuse failures only for requests already waiting when the failure occurred."""

    if not failure_path.is_file():
        return None
    try:
        row = load_json(failure_path)
    except (OSError, UnicodeError, ValueError, ProofEngineError):
        return None
    if not isinstance(row, dict) or row.get("schema_version") != CACHE_SCHEMA_VERSION:
        return None
    if row.get("check_id") != check_id or row.get("cache_key") != cache_key:
        return None
    finished_unix_ns = row.get("finished_unix_ns")
    reason = row.get("reason")
    if (
        not isinstance(finished_unix_ns, int)
        or isinstance(finished_unix_ns, bool)
        or finished_unix_ns < request_started_unix_ns
        or not isinstance(reason, str)
        or not reason
    ):
        return None
    return reason


def run_registered_check_incremental(
    paths: ProjectPaths,
    check_id: str,
    *,
    fresh_after_unix_ns: int | None = None,
) -> IncrementalCheckResult:
    """Run one changed check or reuse an exact successful receipt.

    The per-check lock provides cross-process single-flight.  Resource slots
    bound different checks across concurrent Proof Engine processes in this
    project.  Successful receipts are development accelerators only; official
    admission and transition APIs continue to request fresh checks.
    """

    request_started_unix_ns = time.time_ns()
    slot_count = configured_max_parallel_checks(paths)
    timeout_seconds = _lock_timeout(paths)
    cache_root = _cache_root(paths)
    token = _check_token(check_id)
    cache_path = cache_root / "receipts" / f"{token}.json"
    failure_path = cache_root / "failures" / f"{token}.json"
    lock_path = cache_root / "locks" / f"check-{token}.lock"

    with _exclusive_lock(lock_path, timeout_seconds=timeout_seconds):
        item = validate_registered_check_contract(paths, check_id)
        cache_key = _cache_key(paths, check_id, item)
        cached = _cached_result(
            paths,
            cache_path=cache_path,
            check_id=check_id,
            item=item,
            cache_key=cache_key,
            fresh_after_unix_ns=fresh_after_unix_ns,
        )
        if cached is not None:
            return cached
        concurrent_failure = _concurrent_cached_failure(
            failure_path=failure_path,
            check_id=check_id,
            cache_key=cache_key,
            request_started_unix_ns=request_started_unix_ns,
        )
        if concurrent_failure is not None:
            raise ValidationError(
                f"single-flight check {check_id} reused a concurrent failure: "
                + concurrent_failure
            )

        with _resource_slot(
            cache_root,
            slot_count=slot_count,
            timeout_seconds=timeout_seconds,
        ):
            before_item = validate_registered_check_contract(paths, check_id)
            before_key = _cache_key(paths, check_id, before_item)
            try:
                receipt = _run_check(paths.root, check_id, before_item, paths=paths)
            except (ProofEngineError, OSError, TimeoutError) as exc:
                try:
                    failed_item = validate_registered_check_contract(paths, check_id)
                    failed_key = _cache_key(paths, check_id, failed_item)
                except (ProofEngineError, OSError, TimeoutError):
                    pass
                else:
                    if failed_key == before_key:
                        failure_path.parent.mkdir(parents=True, exist_ok=True)
                        atomic_write_json(
                            failure_path,
                            {
                                "schema_version": CACHE_SCHEMA_VERSION,
                                "check_id": check_id,
                                "cache_key": failed_key,
                                "finished_unix_ns": time.time_ns(),
                                "reason": str(exc),
                            },
                        )
                raise
            after_item = validate_registered_check_contract(paths, check_id)
            after_key = _cache_key(paths, check_id, after_item)
            if before_key != after_key:
                raise ValidationError(
                    f"check {check_id} inputs or execution contract changed while it ran"
                )
            receipt_payload = receipt.as_json()
            cache_path.parent.mkdir(parents=True, exist_ok=True)
            atomic_write_json(
                cache_path,
                {
                    "schema_version": CACHE_SCHEMA_VERSION,
                    "check_id": check_id,
                    "cache_key": after_key,
                    "check_sha256": sha256_json(after_item),
                    "finished_unix_ns": time.time_ns(),
                    "receipt": receipt_payload,
                    "receipt_sha256": sha256_json(receipt_payload),
                },
            )
            failure_path.unlink(missing_ok=True)
            return IncrementalCheckResult(
                check_id=check_id,
                disposition="executed",
                cache_key=after_key,
                receipt=receipt,
            )


def run_registered_checks_incremental(
    paths: ProjectPaths,
    check_ids: set[str] | list[str] | tuple[str, ...],
    *,
    fresh: bool = False,
    fresh_after_unix_ns: int | None = None,
    jobs: int | None = None,
) -> IncrementalCheckBatch:
    unique_ids = sorted(set(check_ids))
    batch = IncrementalCheckBatch()
    if not unique_ids:
        return batch
    worker_count = min(_worker_count(paths, jobs), len(unique_ids))
    if fresh and fresh_after_unix_ns is not None:
        raise ValidationError(
            "fresh and fresh_after_unix_ns are mutually exclusive"
        )
    effective_fresh_after = time.time_ns() if fresh else fresh_after_unix_ns
    with ThreadPoolExecutor(max_workers=worker_count) as executor:
        futures = {
            executor.submit(
                run_registered_check_incremental,
                paths,
                check_id,
                fresh_after_unix_ns=effective_fresh_after,
            ): check_id
            for check_id in unique_ids
        }
        for future in as_completed(futures):
            check_id = futures[future]
            try:
                batch.results.append(future.result())
            except (ProofEngineError, OSError, TimeoutError) as exc:
                batch.failures.append({"check_id": check_id, "reason": str(exc)})
    batch.results.sort(key=lambda value: value.check_id)
    batch.failures.sort(key=lambda value: value["check_id"])
    return batch
