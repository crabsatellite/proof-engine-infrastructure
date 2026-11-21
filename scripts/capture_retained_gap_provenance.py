from __future__ import annotations

import argparse
import json
import subprocess
from datetime import datetime, timezone
from pathlib import Path


def run(*parts: str, cwd: Path) -> str:
    completed = subprocess.run(parts, cwd=cwd, capture_output=True, text=True, check=False)
    if completed.returncode != 0:
        raise SystemExit(completed.stderr.strip() or f"command failed: {' '.join(parts)}")
    return completed.stdout.strip()


def sha256(path: Path) -> str:
    import hashlib

    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def role(path: Path) -> str:
    name = path.name
    if name.startswith("test_"):
        return "source-test"
    if name.startswith("manage_") or name == "proof_graph_lock.py":
        return "lifecycle-and-locking"
    if "gate" in name or name.startswith("check_"):
        return "fail-closed-gate"
    if name.startswith("audit_") or name.startswith("certify_"):
        return "audit-and-derived-closure"
    if name.startswith("refresh_") or name.startswith("sync_"):
        return "derived-state"
    if path.suffix == ".json":
        return "live-machine-ledger"
    return "source-documentation"


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    source = args.source.resolve()
    repo = Path(run("git", "rev-parse", "--show-toplevel", cwd=source)).resolve()
    selected = sorted(
        {
            *source.glob("*.py"),
            *source.glob("*.json"),
            *(source / name for name in ("README.md", "PROOF_GRAPH.md", "MANUSCRIPT_BOUNDARY.md")),
        }
    )
    selected = [path for path in selected if path.is_file()]
    all_files = [path for path in source.rglob("*") if path.is_file()]
    subprojects = [path for path in (source / "subprojects").iterdir() if path.is_dir()]
    status = run("git", "status", "--porcelain", "--untracked-files=all", "--", ".", cwd=source)
    payload = {
        "schema_version": 1,
        "package_version": "1.0.0",
        "captured_at": datetime.now(timezone.utc).replace(microsecond=0).isoformat(),
        "source": {
            "repository_root": str(repo).replace("\\", "/"),
            "repository_remote": run("git", "remote", "get-url", "origin", cwd=source),
            "head": run("git", "rev-parse", "HEAD", cwd=source),
            "relative_path": str(source.relative_to(repo)).replace("\\", "/"),
            "dirty": bool(status),
            "dirty_entries": status.splitlines(),
        },
        "inventory_policy": (
            "Every top-level Python and JSON file plus the three architectural "
            "documents is hashed. Mathematical subproject contents are counted "
            "but deliberately not copied into the generic package."
        ),
        "counts": {
            "all_source_files": len(all_files),
            "subproject_directories": len(subprojects),
            "hashed_infrastructure_files": len(selected),
        },
        "files": [
            {
                "path": str(path.relative_to(source)).replace("\\", "/"),
                "sha256": sha256(path),
                "size": path.stat().st_size,
                "role": role(path),
            }
            for path in selected
        ],
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(
        json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(
        f"captured {len(selected)} infrastructure files from {source} -> {args.output}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
