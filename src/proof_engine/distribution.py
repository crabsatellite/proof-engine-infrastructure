"""Curated public inputs; private captured provenance is configuration data."""
from pathlib import Path
import json
import re
from .errors import ValidationError

ROOT_FILES = {".gitignore", "README.md", "CHANGELOG.md", "LICENSE", "pyproject.toml", "PERSONAL_CONFIGURATION.md", "release-baseline.json"}
FOLDERS = {"src", "scripts", "docs", "examples", "tests"}
SUFFIXES = {".py", ".md", ".json", ".toml", ".ps1", ".txt", ".cnf"}
GENERATED_PARTS = {"__pycache__", ".proof-engine", ".git", "dist", "build", ".venv"}


def source_files(root: Path) -> list[Path]:
    root = root.resolve()
    files = [root / name for name in ROOT_FILES]
    for folder in FOLDERS:
        files.extend(p for p in (root / folder).rglob("*") if p.is_file()
                     and not GENERATED_PARTS.intersection(p.relative_to(root).parts)
                     and (folder != "examples" or p.name == "README.md")
                     and (p.suffix in SUFFIXES or p.name == "LICENSE"))
    for path in files:
        if not path.is_file() or not path.resolve().is_relative_to(root):
            raise ValidationError("Public distribution input missing or outside root")
        if ".private." in path.name or any(x in {"private", "sessions", "credentials"} for x in path.relative_to(root).parts):
            raise ValidationError("Private input cannot enter the public distribution")
        text = path.read_text(encoding="utf-8")
        if re.search(r"[A-Za-z]:[\\/](?:Users[\\/](?!Public)|Dev[\\/][A-Za-z0-9_.-]+)", text, re.I):
            raise ValidationError(f"Private machine path in distribution input: {path.relative_to(root)}")
    return sorted(set(files))
