from __future__ import annotations

import re
from pathlib import Path
from typing import Any

from .errors import ValidationError


LEAN_MEMORY_MIB = 16384


def _command_text(command: list[str], *, cwd: Path) -> str:
    """Return the command plus any directly invoked wrapper script text."""

    parts = list(command)
    for index, part in enumerate(command):
        candidate = Path(part)
        suffix = candidate.suffix.lower()
        directly_invoked_python = (
            suffix == ".py"
            and index > 0
            and Path(command[index - 1]).name.lower().startswith("python")
        )
        if suffix not in {".ps1", ".bat", ".cmd"} and not directly_invoked_python:
            continue
        script = candidate if candidate.is_absolute() else cwd / candidate
        if script.is_file():
            try:
                parts.append(script.read_text(encoding="utf-8"))
            except UnicodeDecodeError:
                parts.append(script.read_text(encoding="utf-8-sig"))
    return "\n".join(parts)


def validate_lean_memory_cap(
    command: list[str],
    *,
    cwd: Path,
    declared_mib: Any = None,
    required_mib: int = LEAN_MEMORY_MIB,
) -> int:
    """Require one explicit project-selected cap independently of scheduling.

    Each formalization process is independently bounded.  Proof Engine does
    not sum memory or coordinate independent projects.  The incremental
    registered-check runner may separately bound concurrent checks inside one
    project; that scheduling never changes this per-process cap.
    """

    if declared_mib is not None:
        if not isinstance(declared_mib, int) or isinstance(declared_mib, bool):
            raise ValidationError("formalization check memory_mib must be an integer")
        if declared_mib != required_mib:
            raise ValidationError(
                f"formalization check memory_mib must be exactly {required_mib}"
            )

    text = _command_text(command, cwd=cwd)
    matches = [
        int(value)
        for value in (
            re.findall(r"(?<![A-Za-z0-9_])-M\s*([0-9]+)\b", text)
            + re.findall(
                r"--memory(?:\s|=|[\"',])+([0-9]+)\b",
                text,
                flags=re.IGNORECASE,
            )
        )
    ]
    if not matches:
        raise ValidationError(
            f"formalization check must explicitly cap every Lean process with "
            f"-M{required_mib}"
        )
    unexpected = sorted(set(matches) - {required_mib})
    if unexpected:
        values = ", ".join(str(value) for value in unexpected)
        raise ValidationError(
            f"formalization check has nonstandard Lean memory cap(s): {values}; "
            f"every process must use -M{required_mib}"
        )
    return required_mib


def run_build_resource_self_check() -> None:
    """Regression-check the per-process cap independently of scheduling."""

    cwd = Path.cwd()
    accepted = (
        ["lake", "env", "lean", "-M", "16384", "Entry.lean"],
        ["lake", "env", "lean", "-M16384", "Entry.lean"],
    )
    for command in accepted:
        if validate_lean_memory_cap(command, cwd=cwd) != LEAN_MEMORY_MIB:
            raise ValidationError("Lean memory cap self-check rejected -M16384")

    rejected = (
        ["lean", "Entry.lean"],
        ["lean", "-M8192", "Entry.lean"],
        ["lean", "-M32768", "Entry.lean"],
        ["lean", "-M16384", "Entry.lean", "-M32768"],
    )
    for command in rejected:
        try:
            validate_lean_memory_cap(command, cwd=cwd)
        except ValidationError:
            continue
        raise ValidationError(
            "Lean memory cap self-check accepted a missing or non-16GiB cap"
        )

    try:
        validate_lean_memory_cap(
            accepted[0], cwd=cwd, declared_mib=32768
        )
    except ValidationError:
        pass
    else:
        raise ValidationError("Lean memory cap self-check accepted memory_mib=32768")
