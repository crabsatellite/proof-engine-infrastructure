from __future__ import annotations

import re
import subprocess
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from .errors import ValidationError
from .io import (
    bounded_output_tails,
    load_json,
    project_relative,
    resolve_inside,
    sha256_bytes,
    utc_now,
)
from .paths import ProjectPaths
from .process_tree import run_process_tree


@dataclass(frozen=True)
class BuildReceipt:
    step_id: str
    command: list[str]
    cwd: str
    started_at: str
    finished_at: str
    exit_code: int
    stdout_sha256: str
    stderr_sha256: str
    stdout_tail: str
    stderr_tail: str


def _required_documents(root: Path, rows: Any) -> int:
    if not isinstance(rows, list):
        raise ValidationError("build.required_documents must be an array")
    for number, item in enumerate(rows):
        if not isinstance(item, dict):
            raise ValidationError(f"required document {number} must be an object")
        path = resolve_inside(root, item.get("path", ""), must_exist=True)
        if not path.is_file():
            raise ValidationError(f"required document is not a file: {path}")
        text = path.read_text(encoding=str(item.get("encoding", "utf-8")))
        markers = item.get("markers", [])
        forbidden = item.get("forbidden_markers", [])
        if not isinstance(markers, list) or not all(isinstance(value, str) for value in markers):
            raise ValidationError(f"required document {number}.markers is malformed")
        if not isinstance(forbidden, list) or not all(
            isinstance(value, str) for value in forbidden
        ):
            raise ValidationError(
                f"required document {number}.forbidden_markers is malformed"
            )
        missing = [marker for marker in markers if marker not in text]
        present = [marker for marker in forbidden if marker in text]
        if missing:
            raise ValidationError(
                f"documentation gate missing markers in {project_relative(root, path)}: "
                + ", ".join(missing)
            )
        if present:
            raise ValidationError(
                f"documentation gate found stale markers in {project_relative(root, path)}: "
                + ", ".join(present)
            )
    return len(rows)


def _run_step(root: Path, item: dict[str, Any]) -> BuildReceipt:
    step_id = item.get("id")
    if not isinstance(step_id, str) or not step_id.strip():
        raise ValidationError("build step has no id")
    command = item.get("command")
    if not isinstance(command, list) or not command or not all(
        isinstance(part, str) and part for part in command
    ):
        raise ValidationError(f"build step {step_id}.command must be a string array")
    cwd = resolve_inside(root, item.get("cwd", "."), must_exist=True)
    if not cwd.is_dir():
        raise ValidationError(f"build step {step_id} cwd is not a directory")
    started = utc_now()
    try:
        completed = run_process_tree(
            command,
            cwd=cwd,
            stdin=subprocess.DEVNULL,
            shell=False,
            capture_output=True,
            timeout=int(item.get("timeout_seconds", 600)),
            check=False,
        )
    except FileNotFoundError as exc:
        raise ValidationError(
            f"build step {step_id} executable not found: {command[0]}"
        ) from exc
    except subprocess.TimeoutExpired as exc:
        raise ValidationError(f"build step {step_id} exceeded its timeout") from exc
    finished = utc_now()
    required_exit = int(item.get("required_exit_code", 0))
    stdout_text = completed.stdout.decode("utf-8", errors="replace")
    stderr_text = completed.stderr.decode("utf-8", errors="replace")
    if completed.returncode != required_exit:
        raise ValidationError(
            f"build step {step_id} exited {completed.returncode}, expected {required_exit}; "
            + bounded_output_tails(stdout_text, stderr_text)
        )
    required = item.get("required_stdout_regex")
    if required is not None and re.search(str(required), stdout_text, re.MULTILINE) is None:
        raise ValidationError(f"build step {step_id} required stdout pattern was absent")
    forbidden = item.get("forbidden_output_regex")
    if forbidden is not None and re.search(
        str(forbidden), stdout_text + "\n" + stderr_text, re.MULTILINE
    ):
        raise ValidationError(f"build step {step_id} produced forbidden output")
    return BuildReceipt(
        step_id=step_id,
        command=list(command),
        cwd=project_relative(root, cwd),
        started_at=started,
        finished_at=finished,
        exit_code=completed.returncode,
        stdout_sha256=sha256_bytes(completed.stdout),
        stderr_sha256=sha256_bytes(completed.stderr),
        stdout_tail=stdout_text[-4000:],
        stderr_tail=stderr_text[-4000:],
    )


def run_project_build(paths: ProjectPaths) -> tuple[int, list[BuildReceipt]]:
    payload = load_json(paths.build)
    if not isinstance(payload, dict) or payload.get("schema_version") != 1:
        raise ValidationError("build.json schema_version must be 1")
    document_count = _required_documents(paths.root, payload.get("required_documents"))
    steps = payload.get("steps")
    if not isinstance(steps, list):
        raise ValidationError("build.steps must be an array")
    seen: set[str] = set()
    receipts: list[BuildReceipt] = []
    for item in steps:
        if not isinstance(item, dict):
            raise ValidationError("build step must be an object")
        step_id = item.get("id")
        if step_id in seen:
            raise ValidationError(f"duplicate build step id: {step_id}")
        seen.add(step_id)
        receipts.append(_run_step(paths.root, item))
    return document_count, receipts
