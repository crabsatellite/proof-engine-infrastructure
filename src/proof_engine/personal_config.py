"""Optional, local-only extensions; the distributed default contains no profile."""
from __future__ import annotations

import json
import os
import re
from pathlib import Path
from typing import Any

from .errors import ValidationError


ENVIRONMENT_VARIABLE = "PROOF_ENGINE_CONFIG"
LEAN_GRAPH_PRIVATE_POLICY_KEY = "lean_graph_private_policy"


def _reject_duplicate_object_pairs(
    pairs: list[tuple[str, Any]],
) -> dict[str, Any]:
    value: dict[str, Any] = {}
    for key, item in pairs:
        if key in value:
            raise ValueError("duplicate JSON object key")
        value[key] = item
    return value


def profile_path() -> Path | None:
    explicit = os.environ.get(ENVIRONMENT_VARIABLE)
    if explicit is not None:
        return Path(explicit).expanduser().resolve() if explicit.strip() else None
    path = Path.home() / ".config" / "proof-engine" / "infrastructure.private.json"
    return path if path.is_file() else None


def load_profile() -> dict[str, Any]:
    path = profile_path()
    if path is None:
        return {}
    try:
        value = json.loads(
            path.read_text(encoding="utf-8-sig"),
            object_pairs_hook=_reject_duplicate_object_pairs,
        )
    except (OSError, ValueError) as exc:
        raise ValidationError("The selected personal profile cannot be read") from exc
    if (
        not isinstance(value, dict)
        or type(value.get("schema_version")) is not int
        or value.get("schema_version") != 1
    ):
        raise ValidationError("Personal profile schema_version must be 1")
    for name in ("positioning", "public_web", "language_policy", "release", "bibliography", "publication", "instructions", "runtime"):
        if name in value and not isinstance(value[name], dict):
            raise ValidationError(f"Personal profile section {name} must be an object")
    if value.get("release", {}).get("update_policy", "pinned") not in {"pinned", "latest"}:
        raise ValidationError("Personal release.update_policy must be pinned or latest")
    for name, keys in {"language_policy": ("mandatory_gates", "workflow_tokens"), "bibliography": ("author_aliases",)}.items():
        for key in keys:
            entries = value.get(name, {}).get(key, [])
            if not isinstance(entries, list) or not all(isinstance(x, str) and x.strip() for x in entries):
                raise ValidationError(f"Personal {name}.{key} must be a string array")
    message = value.get("positioning", {}).get("policy_message")
    if message is not None and (not isinstance(message, str) or not message.strip()):
        raise ValidationError("Personal positioning.policy_message must be a nonempty string")
    runtime = value.get("runtime", {})
    if LEAN_GRAPH_PRIVATE_POLICY_KEY in runtime:
        private_policy = runtime[LEAN_GRAPH_PRIVATE_POLICY_KEY]
        if not isinstance(private_policy, dict):
            raise ValidationError(
                f"Personal runtime.{LEAN_GRAPH_PRIVATE_POLICY_KEY} must be an object"
            )
        expected_fields = {"schema_version", "path", "sha256"}
        if set(private_policy) != expected_fields:
            raise ValidationError(
                f"Personal runtime.{LEAN_GRAPH_PRIVATE_POLICY_KEY} fields must be exact"
            )
        if (
            type(private_policy["schema_version"]) is not int
            or private_policy["schema_version"] != 1
        ):
            raise ValidationError(
                f"Personal runtime.{LEAN_GRAPH_PRIVATE_POLICY_KEY}.schema_version must be 1"
            )
        policy_path = private_policy["path"]
        if (
            not isinstance(policy_path, str)
            or not policy_path.strip()
            or not policy_path.endswith(".private.json")
        ):
            raise ValidationError(
                f"Personal runtime.{LEAN_GRAPH_PRIVATE_POLICY_KEY}.path must name "
                "a .private.json file"
            )
        if (
            not isinstance(private_policy["sha256"], str)
            or re.fullmatch(r"[0-9a-fA-F]{64}", private_policy["sha256"]) is None
        ):
            raise ValidationError(
                f"Personal runtime.{LEAN_GRAPH_PRIVATE_POLICY_KEY}.sha256 must be "
                "a SHA-256 digest"
            )
    return value


def section(name: str) -> dict[str, Any]:
    value = load_profile().get(name, {})
    if not isinstance(value, dict):
        raise ValidationError(f"Personal profile section {name} must be an object")
    return value


def instruction_paths(topic: str) -> list[Path]:
    profile = load_profile()
    instructions = profile.get("instructions", {})
    if not isinstance(instructions, dict):
        raise ValidationError("Personal profile instructions must be an object")
    values = instructions.get(topic, [])
    if not isinstance(values, list) or not all(isinstance(x, str) and x for x in values):
        raise ValidationError("Personal instruction paths must be a string array")
    base = profile_path()
    if base is None:
        return []
    paths = [(base.parent / value).resolve() for value in values]
    if any(not path.is_file() for path in paths):
        raise ValidationError("A selected personal instruction file is missing")
    return paths


def _main(argv: list[str] | None = None) -> int:
    import argparse
    parser = argparse.ArgumentParser(description="Read optional local policy without exporting it")
    parser.add_argument("command", choices=("status", "instructions", "evidence"))
    parser.add_argument("--topic", default="writing")
    args = parser.parse_args(argv)
    if args.command == "status":
        profile = load_profile()
        print(json.dumps({"configured": bool(profile), "schema_version": profile.get("schema_version"),
                          "sections": sorted(k for k in profile if k != "schema_version")}))
    elif args.command == "instructions":
        for path in instruction_paths(args.topic):
            print(path)
    else:
        profile = load_profile()
        base = profile_path()
        values = profile.get("private_evidence", [])
        if not isinstance(values, list) or not all(isinstance(x, str) and x for x in values):
            raise ValidationError("Private evidence references must be a string array")
        for value in values:
            path = (base.parent / value).resolve()
            if not path.is_file():
                raise ValidationError("Configured private evidence is missing")
            print(path)
    return 0


def main(argv: list[str] | None = None) -> int:
    try:
        return _main(argv)
    except ValidationError as exc:
        import sys
        print(f"proof-engine-config: FAIL: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
