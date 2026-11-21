from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

if __package__ in {None, ""}:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from proof_engine.errors import ValidationError
from proof_engine.lean_batch import (
    _capture_lake_environment,
    _lean_output_path,
    compile_lean_modules,
    local_lean_module_closure,
    project_external_lean_artifact_roots,
)
from proof_engine.process_tree import run_process_tree


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="compile one semantic Gate through a Windows-safe local closure"
    )
    parser.add_argument("--project-root", required=True)
    parser.add_argument("--lean-root", required=True)
    parser.add_argument("--entry-module", required=True)
    parser.add_argument("--output-olean", required=True)
    parser.add_argument("--output-ilean", required=True)
    parser.add_argument("-M", dest="memory_mib", type=int, required=True)
    return parser


def _extended(path: Path) -> str:
    absolute = path.resolve()
    if os.name == "nt":
        return f"\\\\?\\{absolute}"
    return str(absolute)


def main(argv: list[str] | None = None) -> int:
    args = _parser().parse_args(argv)
    if args.memory_mib != 16384:
        raise ValidationError("managed semantic Gate build requires -M16384")

    project_root = Path(args.project_root).resolve()
    lean_root = Path(args.lean_root).resolve()
    entry_module = str(args.entry_module)
    closure = local_lean_module_closure(lean_root, [entry_module])
    if not closure or closure[-1] != entry_module:
        raise ValidationError(
            f"semantic Gate entry is not a local Lean source: {entry_module}"
        )
    dependencies = closure[:-1]
    external_roots = project_external_lean_artifact_roots(
        project_root, lean_root, closure
    )

    if dependencies:
        result = compile_lean_modules(
            lean_root,
            dependencies,
            memory_mib=args.memory_mib,
            keep_going=False,
            jobs=1,
            min_free_memory_gib=0,
            max_cpu_percent=100,
            extra_lean_paths=external_roots,
        )
        failed = [
            row
            for row in result.get("results", [])
            if row.get("status") != "passed"
        ]
        if failed:
            diagnostic = "\n".join(
                f"{row.get('module')}: {row.get('diagnostic', row.get('status'))}"
                for row in failed
            )
            raise ValidationError(
                "semantic Gate dependency compilation failed:\n" + diagnostic
            )

    lake = shutil.which("lake")
    if lake is None:
        raise ValidationError("managed semantic Gate build requires lake on PATH")
    base_environment = dict(os.environ)
    base_environment["PROOF_ENGINE_ENTITY_BUILD"] = "1"
    base_environment["PROOF_ENGINE_BATCH_COMPILE"] = "1"
    canonical_environment = _capture_lake_environment(
        lake, lean_root, base_environment
    )
    lean = shutil.which("lean", path=canonical_environment.get("PATH"))
    if lean is None:
        raise ValidationError("lake env does not expose a Lean executable")

    batch_root = lean_root / "b" / "lib" / "lean"
    inherited_lean_path = canonical_environment.get("LEAN_PATH", "")
    canonical_environment["LEAN_PATH"] = os.pathsep.join(
        part
        for part in (
            _extended(batch_root),
            *(str(path.resolve()) for path in external_roots),
            inherited_lean_path,
        )
        if part
    )
    canonical_environment.update(
        {
            "PROOF_ENGINE_ENTITY_BUILD": "1",
            "PROOF_ENGINE_BATCH_COMPILE": "1",
        }
    )

    relative = Path(*entry_module.split("."))
    source = lean_root / relative.with_suffix(".lean")
    output_olean = Path(args.output_olean).resolve()
    output_ilean = Path(args.output_ilean).resolve()
    output_olean.parent.mkdir(parents=True, exist_ok=True)
    output_ilean.parent.mkdir(parents=True, exist_ok=True)
    command = [
        lean,
        _extended(source),
        "-o",
        _extended(output_olean),
        "-i",
        _extended(output_ilean),
        "--trust=0",
        "-DwarningAsError=true",
        f"-M{args.memory_mib}",
    ]
    try:
        completed = run_process_tree(
            command,
            cwd=lean_root,
            env=canonical_environment,
            stdin=subprocess.DEVNULL,
            text=True,
            encoding="utf-8",
            errors="replace",
            capture_output=True,
            timeout=600,
            check=False,
            job_memory_limit_bytes=args.memory_mib * 1024 * 1024,
        )
    except subprocess.TimeoutExpired as exc:
        raise ValidationError("semantic Gate Entry compile exceeded 600 seconds") from exc
    if completed.returncode != 0:
        diagnostic = "\n".join(
            part.strip()
            for part in (completed.stdout or "", completed.stderr or "")
            if part.strip()
        )
        raise ValidationError(
            "semantic Gate Entry compile failed:\n" + diagnostic[-16000:]
        )
    if not output_olean.is_file():
        raise ValidationError("Lean succeeded without producing the Gate .olean")

    print(
        json.dumps(
            {
                "entry_module": entry_module,
                "dependency_module_count": len(dependencies),
                "external_artifact_roots": [str(path) for path in external_roots],
                "output_olean": str(output_olean),
                "status": "passed",
            },
            sort_keys=True,
        )
    )
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (OSError, ValidationError) as exc:
        print(f"proof-engine managed Gate build failed: {exc}", file=sys.stderr)
        raise SystemExit(1)
