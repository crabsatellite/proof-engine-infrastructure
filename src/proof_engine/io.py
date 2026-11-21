from __future__ import annotations

import hashlib
import json
import os
import socket
import sys
import tempfile
import time
import uuid
import ctypes
from contextlib import contextmanager
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Iterator, Mapping

from .errors import LockError, ValidationError


def utc_now() -> str:
    return datetime.now(timezone.utc).replace(microsecond=0).isoformat()


def require_nonempty_file(path: Path, *, label: str) -> None:
    if path.is_file():
        with path.open("rb") as stream:
            for chunk in iter(lambda: stream.read(65536), b""):
                if chunk.strip():
                    return
    raise ValidationError(f"{label} must be a nonempty, nonblank file")


def read_statement_text(path: Path, *, label: str) -> str:
    try:
        text = path.read_text(encoding="utf-8-sig")
    except (OSError, UnicodeError) as exc:
        raise ValidationError(f"{label} must contain UTF-8 statement text") from exc
    if not text.strip():
        raise ValidationError(f"{label} must contain nonblank statement text")
    return text


def require_binding_artifact(path: Path, *, role: str, label: str) -> None:
    require_nonempty_file(path, label=label)
    if role == "statement" or (role == "source" and path.suffix.lower() in {".tex", ".md", ".txt", ".lean"}):
        read_statement_text(path, label=label)


def canonical_bytes(value: Any) -> bytes:
    return (
        json.dumps(value, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
    ).encode("utf-8")


def bounded_output_tails(
    stdout_text: str,
    stderr_text: str,
    *,
    per_stream_limit: int = 4000,
) -> str:
    """Return actionable, bounded diagnostics from both process streams."""

    if per_stream_limit < 1:
        raise ValueError("per_stream_limit must be positive")
    stdout_tail = stdout_text[-per_stream_limit:] or "<empty>"
    stderr_tail = stderr_text[-per_stream_limit:] or "<empty>"
    return f"stdout tail:\n{stdout_tail}\nstderr tail:\n{stderr_tail}"


def load_json(path: Path) -> Any:
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except FileNotFoundError as exc:
        raise ValidationError(f"required JSON file is missing: {path}") from exc
    except json.JSONDecodeError as exc:
        raise ValidationError(
            f"invalid JSON in {path}: line {exc.lineno}, column {exc.colno}: {exc.msg}"
        ) from exc


def load_json_stable(
    path: Path,
    *,
    attempts: int = 8,
    delay_seconds: float = 0.025,
) -> Any:
    """Read one JSON file from a stable on-disk generation.

    Proof Engine registries are replaced atomically, but a reader may still
    begin immediately before a concurrent replacement and finish immediately
    after it.  Reading identical bytes twice turns that scheduling race into a
    bounded retry instead of a false semantic-drift diagnosis.
    """

    if attempts < 1:
        raise ValueError("attempts must be positive")
    last_missing = False
    last_blocked = False
    for attempt in range(attempts):
        try:
            first = path.read_bytes()
            second = path.read_bytes()
            last_missing = False
            last_blocked = False
        except FileNotFoundError:
            last_missing = True
            last_blocked = False
        except PermissionError:
            last_missing = False
            last_blocked = True
        else:
            if first == second:
                try:
                    return json.loads(first.decode("utf-8"))
                except (UnicodeDecodeError, json.JSONDecodeError) as exc:
                    if attempt + 1 == attempts:
                        if isinstance(exc, json.JSONDecodeError):
                            raise ValidationError(
                                f"invalid JSON in {path}: line {exc.lineno}, "
                                f"column {exc.colno}: {exc.msg}"
                            ) from exc
                        raise ValidationError(f"invalid UTF-8 JSON in {path}") from exc
        if attempt + 1 < attempts:
            time.sleep(delay_seconds * (attempt + 1))
    if last_missing:
        raise ValidationError(f"required JSON file is missing: {path}")
    if last_blocked:
        raise ValidationError(
            f"concurrent registry read did not stabilize: {path}; retry after the writer finishes"
        )
    raise ValidationError(
        f"concurrent registry write did not stabilize: {path}; retry after the writer finishes"
    )


def sha256_bytes(payload: bytes) -> str:
    return hashlib.sha256(payload).hexdigest()


def sha256_file(path: Path) -> str:
    try:
        digest = hashlib.sha256()
        with path.open("rb") as stream:
            for block in iter(lambda: stream.read(1024 * 1024), b""):
                digest.update(block)
        return digest.hexdigest()
    except FileNotFoundError as exc:
        raise ValidationError(f"hashed file is missing: {path}") from exc


def sha256_json(value: Any) -> str:
    return sha256_bytes(canonical_bytes(value))


def normalize_hash(value: str) -> str:
    value = value.strip().lower()
    if len(value) != 64 or any(ch not in "0123456789abcdef" for ch in value):
        raise ValidationError(f"invalid SHA-256 value: {value!r}")
    return value


def resolve_inside(root: Path, raw: str | Path, *, must_exist: bool = False) -> Path:
    root = root.resolve()
    value = Path(raw)
    resolved = (value if value.is_absolute() else root / value).resolve()
    try:
        resolved.relative_to(root)
    except ValueError as exc:
        raise ValidationError(f"path escapes project root: {raw}") from exc
    if must_exist and not resolved.exists():
        raise ValidationError(f"declared path does not exist: {raw}")
    return resolved


def project_relative(root: Path, path: Path) -> str:
    return str(path.resolve().relative_to(root.resolve())).replace("\\", "/")


def atomic_write(path: Path, payload: bytes) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, raw_temp = tempfile.mkstemp(prefix=f".{path.name}.", dir=path.parent)
    temp = Path(raw_temp)
    try:
        with os.fdopen(fd, "wb") as stream:
            stream.write(payload)
            stream.flush()
            os.fsync(stream.fileno())
        replace_deadline = time.monotonic() + 30.0
        while True:
            try:
                os.replace(temp, path)
                break
            except PermissionError:
                # On Windows a concurrent reader can transiently retain a
                # sharing handle on a generated JSON view.  Keep the atomic
                # same-directory replacement and wait for that reader instead
                # of turning harmless read concurrency into a failed proof
                # transaction.
                if time.monotonic() >= replace_deadline:
                    raise
                time.sleep(0.05)
    finally:
        cleanup_deadline = time.monotonic() + 5.0
        while temp.exists():
            try:
                temp.unlink()
            except PermissionError:
                if time.monotonic() >= cleanup_deadline:
                    raise
                time.sleep(0.05)


def atomic_write_json(path: Path, value: Any) -> None:
    atomic_write(path, canonical_bytes(value))


def atomic_write_batch(
    files: Mapping[Path, bytes], *, commit_last: Path | None = None
) -> None:
    """Replace several files with rollback on ordinary failures.

    `commit_last` should be the reachability-bearing graph. A process crash may
    leave non-authoritative receipts or generated views, but cannot make the
    graph earned before the supporting files have reached disk.
    """

    ordered = [path for path in files if path != commit_last]
    if commit_last is not None:
        ordered.append(commit_last)
    backups: dict[Path, bytes | None] = {}
    written: list[Path] = []
    try:
        for path in ordered:
            backup_deadline = time.monotonic() + 30.0
            while True:
                try:
                    backups[path] = path.read_bytes() if path.exists() else None
                    break
                except PermissionError:
                    # Match ``atomic_write``'s Windows sharing discipline:
                    # a concurrent parser may transiently hold the old cache
                    # while this transaction snapshots it for rollback.
                    # Preserve fail-closed atomicity and wait for the handle;
                    # never skip the backup or weaken rollback semantics.
                    if time.monotonic() >= backup_deadline:
                        raise
                    time.sleep(0.05)
            atomic_write(path, files[path])
            written.append(path)
    except Exception:
        for path in reversed(written):
            old = backups[path]
            if old is None:
                try:
                    path.unlink()
                except FileNotFoundError:
                    pass
            else:
                atomic_write(path, old)
        raise


@dataclass(frozen=True)
class LockLease:
    path: Path
    token: str
    waited_seconds: float = 0.0


def _process_is_alive(pid: int) -> bool:
    if pid <= 0:
        return False
    if os.name == "nt":
        # ``os.kill(pid, 0)`` is not a reliable cross-process liveness probe
        # on Windows: depending on the Python build and the target process
        # access token it can raise for a perfectly live sibling worker.  A
        # false negative here is catastrophic because the caller is allowed
        # to reclaim the registry lock, producing two concurrent writers.
        # Query the kernel process object instead.  Access-denied means the
        # process exists and must therefore be treated as live/fail-closed.
        process_query_limited_information = 0x1000
        still_active = 259
        kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
        handle = kernel32.OpenProcess(
            process_query_limited_information, False, int(pid)
        )
        if not handle:
            error = ctypes.get_last_error()
            # ERROR_INVALID_PARAMETER is the documented missing-PID result.
            # Every other error, notably ERROR_ACCESS_DENIED, is ambiguous and
            # must not authorize stealing another worker's lock.
            return error != 87
        try:
            exit_code = ctypes.c_ulong()
            if not kernel32.GetExitCodeProcess(handle, ctypes.byref(exit_code)):
                return True
            return exit_code.value == still_active
        finally:
            kernel32.CloseHandle(handle)
    try:
        os.kill(pid, 0)
    except OSError:
        return False
    return True


@contextmanager
def registry_lock(
    path: Path,
    *,
    stale_after_seconds: int = 3600,
    wait_timeout_seconds: float = 1800.0,
    poll_interval_seconds: float = 0.1,
) -> Iterator[LockLease]:
    """Acquire the project registry lock with a bounded cooperative wait.

    Proof Engine commands are intentionally short transactions, but several
    independent workers can finish at nearly the same time.  Failing a later
    worker after thirty seconds turns harmless FIFO serialization into a
    lifecycle error under a full parallel kernelization load.  Retain FIFO
    fairness and stale-lock recovery, but allow a bounded thirty-minute wait
    for the already queued short registry transactions to finish.
    """

    if wait_timeout_seconds < 0:
        raise ValueError("wait_timeout_seconds must be nonnegative")
    if poll_interval_seconds <= 0:
        raise ValueError("poll_interval_seconds must be positive")
    path.parent.mkdir(parents=True, exist_ok=True)
    wait_started = time.monotonic()
    token = str(uuid.uuid4())
    record = {
        "schema_version": 1,
        "token": token,
        "pid": os.getpid(),
        "host": socket.gethostname(),
        "created_at": utc_now(),
        "created_epoch": time.time(),
    }
    payload = canonical_bytes(record)
    # Every contender publishes a FIFO ticket before looking at the lock.
    # Polling O_EXCL directly lets a steady stream of newcomers repeatedly
    # beat an older waiter on Windows, so a healthy project can starve one
    # command until its bounded timeout.  Lexicographic nanosecond tickets
    # serialize the contenders while the lock itself remains the authority.
    ticket = path.with_name(
        f"{path.name}.queue-{time.time_ns():020d}-{os.getpid()}-{token}"
    )
    ticket_fd = os.open(ticket, os.O_WRONLY | os.O_CREAT | os.O_EXCL)
    with os.fdopen(ticket_fd, "wb") as stream:
        stream.write(payload)
        stream.flush()
        os.fsync(stream.fileno())

    def remove_ticket() -> None:
        deadline = time.monotonic() + 5.0
        while True:
            try:
                ticket.unlink(missing_ok=True)
                return
            except PermissionError as error:
                if time.monotonic() >= deadline:
                    raise LockError(
                        f"registry queue ticket could not be removed: {ticket}"
                    ) from error
                time.sleep(0.01)

    acquired = False
    try:
        while True:
            queued = sorted(path.parent.glob(f"{path.name}.queue-*"), key=lambda item: item.name)
            while queued and queued[0] != ticket:
                first = queued[0]
                try:
                    queued_record = load_json(first)
                    queued_age = time.time() - float(queued_record.get("created_epoch", 0))
                    queued_same_host = queued_record.get("host") == socket.gethostname()
                    queued_live = queued_same_host and _process_is_alive(
                        int(queued_record.get("pid", -1))
                    )
                except FileNotFoundError:
                    queued = sorted(
                        path.parent.glob(f"{path.name}.queue-*"), key=lambda item: item.name
                    )
                    continue
                except (OSError, ValidationError, TypeError, ValueError):
                    queued_age, queued_same_host, queued_live = 0, False, True
                queued_stale = (queued_same_host and not queued_live) or (
                    not queued_same_host and queued_age > stale_after_seconds
                )
                if not queued_stale:
                    break
                stale_ticket = first.with_name(f"{first.name}.stale-{uuid.uuid4().hex}")
                try:
                    os.replace(first, stale_ticket)
                    stale_ticket.unlink(missing_ok=True)
                except FileNotFoundError:
                    pass
                except PermissionError:
                    # On Windows another contender can have the ticket open
                    # for inspection between our liveness check and rename.
                    # Preserve the ticket and leave the stale decision to a
                    # later bounded retry; bypassing or unlinking it here
                    # would violate FIFO and could admit concurrent writers.
                    queued = sorted(
                        path.parent.glob(f"{path.name}.queue-*"), key=lambda item: item.name
                    )
                    break
                queued = sorted(
                    path.parent.glob(f"{path.name}.queue-*"), key=lambda item: item.name
                )
            if queued and queued[0] != ticket:
                waited = time.monotonic() - wait_started
                if waited < wait_timeout_seconds:
                    time.sleep(min(poll_interval_seconds, wait_timeout_seconds - waited))
                    continue
                raise LockError(
                    f"proof-engine registry queue timed out after waiting "
                    f"{wait_timeout_seconds:g}s: {path}; inspect queue tickets"
                )
            try:
                fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL)
                with os.fdopen(fd, "wb") as stream:
                    stream.write(payload)
                    stream.flush()
                    os.fsync(stream.fileno())
                acquired = True
                break
            except FileExistsError:
                try:
                    current = load_json(path)
                    age = time.time() - float(current.get("created_epoch", 0))
                    same_host = current.get("host") == socket.gethostname()
                    live = same_host and _process_is_alive(int(current.get("pid", -1)))
                except FileNotFoundError:
                    continue
                except OSError:
                    age, same_host, live = 0, False, True
                except (ValidationError, TypeError, ValueError):
                    age, same_host, live = 0, False, True
                stale_on_this_host = same_host and not live
                stale_on_another_host = not same_host and age > stale_after_seconds
                if stale_on_this_host or stale_on_another_host:
                    stale = path.with_name(f"{path.name}.stale-{uuid.uuid4().hex}")
                    try:
                        os.replace(path, stale)
                        stale.unlink(missing_ok=True)
                    except FileNotFoundError:
                        pass
                    continue
                waited = time.monotonic() - wait_started
                if waited < wait_timeout_seconds:
                    time.sleep(min(poll_interval_seconds, wait_timeout_seconds - waited))
                    continue
                raise LockError(
                    f"proof-engine registry is locked after waiting "
                    f"{wait_timeout_seconds:g}s: {path}; inspect the lock record"
                )
    finally:
        if not acquired:
            remove_ticket()

    acquired_at = time.monotonic()
    waited_seconds = acquired_at - wait_started
    lease = LockLease(
        path=path,
        token=token,
        waited_seconds=waited_seconds,
    )
    try:
        yield lease
    finally:
        held_seconds = time.monotonic() - acquired_at
        release_deadline = time.monotonic() + 5.0
        while True:
            try:
                current = load_json(path)
                if current.get("token") != token:
                    raise LockError(f"lock ownership changed unexpectedly: {path}")
                path.unlink()
                break
            except FileNotFoundError:
                raise LockError(f"lock disappeared before release: {path}")
            except PermissionError as error:
                # Windows can transiently deny unlink while another process
                # has the registry-lock record open for inspection.  Keep the
                # exact token check on every attempt and retry only this
                # sharing violation; ownership is never weakened.
                if time.monotonic() >= release_deadline:
                    raise LockError(
                        f"could not release owned proof-engine registry lock: {path}"
                    ) from error
                time.sleep(0.05)
        remove_ticket()
        # Contention evidence must never extend the lock's critical section or
        # serialize through a second shared log.  Emit one immutable event file
        # only for materially slow waits/holds; the scheduler can aggregate
        # these asynchronously when diagnosing throughput.
        if waited_seconds >= 1.0 or held_seconds >= 1.0:
            event_dir = path.parent / "cache" / "lock-events"
            event_path = event_dir / (
                f"{time.time_ns():020d}-{os.getpid()}-{token}.json"
            )
            try:
                atomic_write(
                    event_path,
                    canonical_bytes(
                        {
                            "schema_version": 1,
                            "lock": path.name,
                            "pid": os.getpid(),
                            "host": socket.gethostname(),
                            "waited_seconds": round(waited_seconds, 6),
                            "held_seconds": round(held_seconds, 6),
                            "released_at": utc_now(),
                            "command": [str(value) for value in sys.argv[:8]],
                        }
                    ),
                )
            except (OSError, ValidationError):
                # Telemetry is advisory.  It must never turn a successfully
                # committed authoritative transaction into a command failure.
                pass


def run_registry_lock_stale_ticket_replace_permission_self_check() -> None:
    """Keep a Windows sharing violation fail-closed without bypassing FIFO."""

    from unittest import mock

    with tempfile.TemporaryDirectory(
        prefix="proof-engine-stale-ticket-permission-self-check-"
    ) as raw_temp:
        path = Path(raw_temp) / "registry.lock.json"
        stale_ticket = path.with_name(
            f"{path.name}.queue-{0:020d}-999999999-dead"
        )
        stale_ticket.write_text(
            json.dumps(
                {
                    "schema_version": 1,
                    "token": "dead",
                    "pid": 999999999,
                    "host": socket.gethostname(),
                    "created_at": "1970-01-01T00:00:00+00:00",
                    "created_epoch": 0,
                }
            ),
            encoding="utf-8",
        )
        with mock.patch.object(
            os,
            "replace",
            side_effect=PermissionError("simulated Windows sharing violation"),
        ):
            try:
                with registry_lock(
                    path,
                    wait_timeout_seconds=0,
                    poll_interval_seconds=0.001,
                ):
                    raise ValidationError(
                        "permission-denied stale ticket bypassed the FIFO queue"
                    )
            except LockError:
                pass
        if not stale_ticket.is_file():
            raise ValidationError(
                "stale-ticket permission self-check removed the valid FIFO ticket"
            )
        if path.exists():
            raise ValidationError(
                "stale-ticket permission self-check admitted a concurrent writer"
            )
