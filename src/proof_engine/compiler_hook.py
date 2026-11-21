from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any

from .errors import ValidationError
from .io import atomic_write_batch, canonical_bytes


ALLOW_ENV = "PROOF_ENGINE_ENTITY_BUILD"
HOOK_MARKER = "proof-engine-lean-guard-v1"


def _managed_project(start: Path) -> Path | None:
    for candidate in (start.resolve(), *start.resolve().parents):
        config = candidate / ".proof-engine" / "lean.json"
        if not config.is_file():
            continue
        try:
            raw = json.loads(config.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            return candidate
        if raw.get("require_compiler_hook", True) is not False:
            return candidate
    return None


def guard_command(
    program: str,
    arguments: list[str],
    *,
    actual: str,
    cwd: Path | None = None,
    environment: dict[str, str] | None = None,
) -> int:
    env = dict(os.environ if environment is None else environment)
    working = Path.cwd() if cwd is None else cwd
    project = _managed_project(working)
    if project is not None and env.get(ALLOW_ENV) != "1":
        print(
            "Proof Engine blocked a raw Lean compiler attempt before startup.\n"
            f"Managed project: {project}\n"
            "Use `proof-engine lean build --entity ENTITY_ID`; the frozen manifest "
            "selects the only permitted command.",
            file=sys.stderr,
        )
        return 86
    try:
        completed = subprocess.run([actual, *arguments], cwd=working, env=env, check=False)
    except FileNotFoundError as exc:
        raise ValidationError(f"guarded compiler executable is missing: {actual}") from exc
    return int(completed.returncode)


def _actual_executable(program: str, hook_dir: Path, old: dict[str, Any]) -> str:
    previous = old.get("executables", {}).get(program) if isinstance(old, dict) else None
    if isinstance(previous, str) and Path(previous).is_file():
        return str(Path(previous).resolve())
    filtered = os.pathsep.join(
        entry
        for entry in os.environ.get("PATH", "").split(os.pathsep)
        if entry and Path(entry).resolve() != hook_dir.resolve()
    )
    resolved = shutil.which(program, path=filtered)
    if resolved is None:
        raise ValidationError(f"cannot install compiler guard; {program} is not on PATH")
    return str(Path(resolved).resolve())


def _guard_script() -> bytes:
    return b'''from __future__ import annotations
import json
import os
import subprocess
import sys
from pathlib import Path

def managed(start: Path):
    for candidate in (start.resolve(), *start.resolve().parents):
        path = candidate / ".proof-engine" / "lean.json"
        if not path.is_file():
            continue
        try:
            raw = json.loads(path.read_text(encoding="utf-8"))
        except Exception:
            return candidate
        if raw.get("require_compiler_hook", True) is not False:
            return candidate
    return None

root = Path(__file__).resolve().parent
mapping = json.loads((root / "mapping.json").read_text(encoding="utf-8"))
program = sys.argv[1]
project = managed(Path.cwd())
if project is not None and os.environ.get("PROOF_ENGINE_ENTITY_BUILD") != "1":
    print("Proof Engine blocked a raw Lean compiler attempt before startup.", file=sys.stderr)
    print(f"Managed project: {project}", file=sys.stderr)
    print("Use `proof-engine lean build --entity ENTITY_ID`.", file=sys.stderr)
    raise SystemExit(86)
raise SystemExit(subprocess.run([mapping["executables"][program], *sys.argv[2:]], check=False).returncode)
'''


def _prepend_user_path(hook_dir: Path) -> None:
    if os.name != "nt":
        return
    import winreg

    key = winreg.OpenKey(
        winreg.HKEY_CURRENT_USER,
        "Environment",
        0,
        winreg.KEY_READ | winreg.KEY_SET_VALUE,
    )
    try:
        try:
            current, value_type = winreg.QueryValueEx(key, "Path")
        except FileNotFoundError:
            current, value_type = "", winreg.REG_EXPAND_SZ
        rows = [item for item in str(current).split(";") if item]
        if not any(Path(item).resolve() == hook_dir.resolve() for item in rows):
            winreg.SetValueEx(
                key,
                "Path",
                0,
                value_type,
                ";".join([str(hook_dir), *rows]),
            )
    finally:
        winreg.CloseKey(key)


def install_compiler_hook(hook_dir: Path | None = None) -> Path:
    if hook_dir is None:
        base = Path(os.environ.get("LOCALAPPDATA", Path.home() / ".local"))
        hook_dir = base / "ProofEngine" / "lean-guard"
    hook_dir = hook_dir.resolve()
    mapping_path = hook_dir / "mapping.json"
    old: dict[str, Any] = {}
    if mapping_path.is_file():
        try:
            candidate = json.loads(mapping_path.read_text(encoding="utf-8"))
            if isinstance(candidate, dict):
                old = candidate
        except (OSError, json.JSONDecodeError):
            pass
    mapping = {
        "schema_version": 1,
        "marker": HOOK_MARKER,
        "executables": {
            name: _actual_executable(name, hook_dir, old) for name in ("lean", "lake")
        },
    }
    launcher = (
        '@echo off\r\npython "%~dp0guard.py" %~n0 %*\r\nexit /b %errorlevel%\r\n'
    ).encode("utf-8")
    shell_launcher = (
        '#!/bin/sh\nexec python3 "$(dirname "$0")/guard.py" "$(basename "$0")" "$@"\n'
    ).encode("utf-8")
    outputs = {
        mapping_path: canonical_bytes(mapping),
        hook_dir / "guard.py": _guard_script(),
    }
    if os.name == "nt":
        outputs[hook_dir / "lean.cmd"] = launcher
        outputs[hook_dir / "lake.cmd"] = launcher
    else:
        outputs[hook_dir / "lean"] = shell_launcher
        outputs[hook_dir / "lake"] = shell_launcher
    atomic_write_batch(outputs)
    if os.name != "nt":
        for name in ("lean", "lake"):
            (hook_dir / name).chmod(0o755)
    _prepend_user_path(hook_dir)
    return hook_dir
