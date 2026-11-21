"""Strict local-only policy data for project-specific compatibility rules."""
from __future__ import annotations

import hashlib
import json
import re
from dataclasses import dataclass
from pathlib import Path, PurePosixPath
from typing import Any

from .errors import ValidationError
from .personal_config import profile_path, section


REFERENCE_KEY = "lean_graph_private_policy"
REFERENCE_SCHEMA_VERSION = 1
POLICY_SCHEMA_VERSION = 1
POLICY_TOP_LEVEL_FIELDS = {
    "schema_version",
    "contract_correction_rules",
    "manifestless_namespace_prefixes",
}
RULE_COMMON_FIELDS = {
    "rule_id",
    "kind",
    "error_id",
    "entity_id",
    "finding_contains",
    "required_contains",
}
RULE_FIELDS = {
    "preapplied_recipe_reorder": RULE_COMMON_FIELDS
    | {"step_id", "uses"},
    "preapplied_semantic_profile_scope": RULE_COMMON_FIELDS
    | {
        "component_ids",
        "dependency_entity_ids",
        "step_id",
        "output_component_ids",
        "binding_source_entity_id",
    },
    "single_check_snapshot_change": RULE_COMMON_FIELDS
    | {"check_id", "evidence_contains"},
    "empty_to_single_check_bootstrap": RULE_COMMON_FIELDS
    | {"check_id"},
}


def _reject_duplicate_object_pairs(
    pairs: list[tuple[str, Any]],
) -> dict[str, Any]:
    value: dict[str, Any] = {}
    for key, item in pairs:
        if key in value:
            raise ValueError("duplicate JSON object key")
        value[key] = item
    return value


def _exact_schema_version(value: Any, expected: int, label: str) -> None:
    if type(value) is not int or value != expected:
        raise ValidationError(f"{label} must be {expected}")


@dataclass(frozen=True)
class LeanGraphLocalPolicy:
    contract_correction_rules: tuple[dict[str, Any], ...] = ()
    manifestless_namespace_prefixes: tuple[str, ...] = ()
    source_sha256: str | None = None


def _exact_fields(value: dict[str, Any], fields: set[str], label: str) -> None:
    missing = sorted(fields - set(value))
    unknown = sorted(set(value) - fields)
    if missing or unknown:
        raise ValidationError(
            f"{label} fields are not exact "
            f"(missing={len(missing)}, unknown={len(unknown)})"
        )


def _nonempty_string(value: Any, label: str) -> str:
    if not isinstance(value, str) or not value.strip():
        raise ValidationError(f"{label} must be a nonempty string")
    return value


def _string_array(
    value: Any,
    label: str,
    *,
    nonempty: bool = True,
    lowercase: bool = False,
) -> list[str]:
    if (
        not isinstance(value, list)
        or (nonempty and not value)
        or not all(isinstance(item, str) and item for item in value)
    ):
        raise ValidationError(f"{label} must be a string array")
    if len(value) != len(set(value)):
        raise ValidationError(f"{label} must not contain duplicates")
    if lowercase and any(item != item.lower() for item in value):
        raise ValidationError(f"{label} entries must be lowercase")
    return list(value)


def _validated_rule(raw: Any, index: int) -> dict[str, Any]:
    label = f"local correction rule {index}"
    if not isinstance(raw, dict):
        raise ValidationError(f"{label} must be an object")
    kind = _nonempty_string(raw.get("kind"), f"{label}.kind")
    fields = RULE_FIELDS.get(kind)
    if fields is None:
        raise ValidationError(f"{label}.kind is unknown")
    _exact_fields(raw, fields, label)
    for name in ("rule_id", "error_id", "entity_id"):
        _nonempty_string(raw[name], f"{label}.{name}")
    _string_array(
        raw["finding_contains"],
        f"{label}.finding_contains",
        lowercase=True,
    )
    _string_array(
        raw["required_contains"],
        f"{label}.required_contains",
        lowercase=True,
    )
    if kind == "preapplied_recipe_reorder":
        _nonempty_string(raw["step_id"], f"{label}.step_id")
        _string_array(raw["uses"], f"{label}.uses")
    elif kind == "preapplied_semantic_profile_scope":
        component_ids = raw["component_ids"]
        if not isinstance(component_ids, dict):
            raise ValidationError(f"{label}.component_ids must be an object")
        _exact_fields(
            component_ids,
            {"normalization", "object", "scope"},
            f"{label}.component_ids",
        )
        for role, component_id in component_ids.items():
            _nonempty_string(component_id, f"{label}.component_ids.{role}")
        _string_array(
            raw["dependency_entity_ids"],
            f"{label}.dependency_entity_ids",
        )
        _nonempty_string(raw["step_id"], f"{label}.step_id")
        _string_array(
            raw["output_component_ids"],
            f"{label}.output_component_ids",
        )
        _nonempty_string(
            raw["binding_source_entity_id"],
            f"{label}.binding_source_entity_id",
        )
    elif kind == "single_check_snapshot_change":
        _nonempty_string(raw["check_id"], f"{label}.check_id")
        _string_array(
            raw["evidence_contains"],
            f"{label}.evidence_contains",
            lowercase=True,
        )
    else:
        _nonempty_string(raw["check_id"], f"{label}.check_id")
    return raw


def parse_lean_graph_local_policy(
    raw: Any, *, source_sha256: str | None = None
) -> LeanGraphLocalPolicy:
    if not isinstance(raw, dict):
        raise ValidationError("Lean graph local policy must be an object")
    _exact_fields(raw, POLICY_TOP_LEVEL_FIELDS, "Lean graph local policy")
    _exact_schema_version(
        raw["schema_version"],
        POLICY_SCHEMA_VERSION,
        "Lean graph local policy schema_version",
    )
    if source_sha256 is not None and re.fullmatch(
        r"[0-9a-f]{64}", source_sha256
    ) is None:
        raise ValidationError("Lean graph local policy source digest is invalid")
    rules_raw = raw["contract_correction_rules"]
    if not isinstance(rules_raw, list):
        raise ValidationError(
            "Lean graph local policy contract_correction_rules must be an array"
        )
    rules = tuple(
        _validated_rule(rule, index)
        for index, rule in enumerate(rules_raw)
    )
    rule_ids = [rule["rule_id"] for rule in rules]
    selectors = [
        (rule["kind"], rule["error_id"], rule["entity_id"])
        for rule in rules
    ]
    if len(rule_ids) != len(set(rule_ids)):
        raise ValidationError("Lean graph local policy rule ids must be unique")
    if len(selectors) != len(set(selectors)):
        raise ValidationError(
            "Lean graph local policy rule selectors must be unique"
        )
    prefixes = _string_array(
        raw["manifestless_namespace_prefixes"],
        "Lean graph local policy manifestless_namespace_prefixes",
        nonempty=False,
    )
    if any(not prefix.endswith(".") for prefix in prefixes):
        raise ValidationError(
            "Lean graph local policy namespace prefixes must end with a dot"
        )
    return LeanGraphLocalPolicy(
        contract_correction_rules=rules,
        manifestless_namespace_prefixes=tuple(prefixes),
        source_sha256=source_sha256,
    )


def load_lean_graph_local_policy() -> LeanGraphLocalPolicy:
    runtime = section("runtime")
    if REFERENCE_KEY not in runtime:
        return LeanGraphLocalPolicy()
    reference = runtime[REFERENCE_KEY]
    if not isinstance(reference, dict):
        raise ValidationError(
            f"Personal runtime.{REFERENCE_KEY} must be an object"
        )
    _exact_fields(
        reference,
        {"schema_version", "path", "sha256"},
        f"Personal runtime.{REFERENCE_KEY}",
    )
    _exact_schema_version(
        reference["schema_version"],
        REFERENCE_SCHEMA_VERSION,
        f"Personal runtime.{REFERENCE_KEY}.schema_version",
    )
    relative = _nonempty_string(
        reference["path"], f"Personal runtime.{REFERENCE_KEY}.path"
    )
    expected_sha256 = _nonempty_string(
        reference["sha256"], f"Personal runtime.{REFERENCE_KEY}.sha256"
    ).lower()
    if re.fullmatch(r"[0-9a-f]{64}", expected_sha256) is None:
        raise ValidationError(
            f"Personal runtime.{REFERENCE_KEY}.sha256 must be a SHA-256 digest"
        )
    base = profile_path()
    if base is None:
        raise ValidationError("Personal Lean graph policy has no profile path")
    path = (base.parent / Path(relative)).resolve()
    if not path.name.endswith(".private.json"):
        raise ValidationError(
            "Personal Lean graph policy path must name a .private.json file"
        )
    try:
        data = path.read_bytes()
    except OSError as exc:
        raise ValidationError(
            "The selected Lean graph local policy cannot be read"
        ) from exc
    actual_sha256 = hashlib.sha256(data).hexdigest()
    if actual_sha256 != expected_sha256:
        raise ValidationError("Lean graph local policy SHA-256 does not match")
    try:
        raw = json.loads(
            data.decode("utf-8-sig"),
            object_pairs_hook=_reject_duplicate_object_pairs,
        )
    except (UnicodeDecodeError, ValueError) as exc:
        raise ValidationError("Lean graph local policy is not valid JSON") from exc
    return parse_lean_graph_local_policy(
        raw,
        source_sha256=actual_sha256,
    )


def _text_contains_all(text: str, values: list[str]) -> bool:
    lowered = text.lower()
    return all(value in lowered for value in values)


def _common_rule_match(rule: dict[str, Any], error: dict[str, Any]) -> bool:
    return bool(
        error.get("error_id") == rule["error_id"]
        and error.get("entity_id") == rule["entity_id"]
        and error.get("kind") == "review-discovered-contract-error"
        and error.get("prior_state") == "open"
        and _text_contains_all(
            str(error.get("finding", "")),
            rule["finding_contains"],
        )
        and _text_contains_all(
            str(error.get("required_correction", "")),
            rule["required_contains"],
        )
    )


def _preapplied_recipe_reorder_matches(
    rule: dict[str, Any],
    error: dict[str, Any],
    *,
    current_manifest: dict[str, Any],
    current_manifest_contract_sha256: str,
    current_component_snapshot: dict[str, str | None],
) -> bool:
    if (
        error.get("manifest_contract_sha256")
        != current_manifest_contract_sha256
        or error.get("semantic_component_snapshot")
        != current_component_snapshot
        or current_manifest.get("entity_id") != rule["entity_id"]
    ):
        return False
    proof_contract = current_manifest.get("proof_contract")
    recipe = (
        proof_contract.get("recipe", [])
        if isinstance(proof_contract, dict)
        else []
    )
    if not isinstance(recipe, list) or len(recipe) != 1:
        return False
    step = recipe[0]
    if (
        not isinstance(step, dict)
        or step.get("id") != rule["step_id"]
        or step.get("uses") != rule["uses"]
    ):
        return False
    bindings = step.get("bindings")
    return bool(
        isinstance(bindings, list)
        and len(bindings) == 2
        and [
            binding.get("source") if isinstance(binding, dict) else None
            for binding in bindings
        ]
        == list(reversed(rule["uses"]))
    )


def _preapplied_semantic_profile_scope_matches(
    rule: dict[str, Any],
    error: dict[str, Any],
    *,
    current_manifest: dict[str, Any],
    current_manifest_contract_sha256: str,
    current_component_snapshot: dict[str, str | None],
) -> bool:
    if (
        error.get("manifest_contract_sha256")
        != current_manifest_contract_sha256
        or error.get("semantic_component_snapshot")
        != current_component_snapshot
        or current_manifest.get("entity_id") != rule["entity_id"]
    ):
        return False
    mathematical_definition = current_manifest.get("mathematical_definition")
    semantic_profile = (
        mathematical_definition.get("semantic_profile")
        if isinstance(mathematical_definition, dict)
        else None
    )
    component_ids = (
        semantic_profile.get("component_ids")
        if isinstance(semantic_profile, dict)
        else None
    )
    if component_ids != rule["component_ids"]:
        return False
    dependencies = current_manifest.get("dependencies")
    if not isinstance(dependencies, list) or [
        dependency.get("entity_id") if isinstance(dependency, dict) else None
        for dependency in dependencies
    ] != rule["dependency_entity_ids"]:
        return False
    proof_contract = current_manifest.get("proof_contract")
    recipe = (
        proof_contract.get("recipe", [])
        if isinstance(proof_contract, dict)
        else []
    )
    if not isinstance(recipe, list) or len(recipe) != 1:
        return False
    step = recipe[0]
    if (
        not isinstance(step, dict)
        or step.get("id") != rule["step_id"]
        or step.get("output_component_ids")
        != rule["output_component_ids"]
    ):
        return False
    bindings = step.get("bindings")
    return bool(
        isinstance(bindings, list)
        and sum(
            1
            for binding in bindings
            if isinstance(binding, dict)
            and binding.get("source")
            == f"entity:{rule['binding_source_entity_id']}"
        )
        == 1
    )


def _single_check_snapshot_change_matches(
    rule: dict[str, Any],
    error: dict[str, Any],
    current_snapshot: dict[str, str],
) -> bool:
    prior_snapshot = error.get("formalization_check_snapshot")
    evidence = "\n".join(
        str(item).lower()
        for item in error.get("evidence", [])
        if isinstance(item, str)
    )
    return bool(
        isinstance(prior_snapshot, dict)
        and set(prior_snapshot) == {rule["check_id"]}
        and set(current_snapshot) == {rule["check_id"]}
        and prior_snapshot != current_snapshot
        and _text_contains_all(evidence, rule["evidence_contains"])
    )


def _empty_to_single_check_bootstrap_matches(
    rule: dict[str, Any],
    error: dict[str, Any],
    current_snapshot: dict[str, str],
) -> bool:
    prior_snapshot = error.get("formalization_check_snapshot")
    manifest_relative = error.get("manifest")
    evidence = error.get("evidence")
    if (
        not isinstance(prior_snapshot, dict)
        or prior_snapshot
        or set(current_snapshot) != {rule["check_id"]}
        or not isinstance(manifest_relative, str)
        or not isinstance(evidence, list)
    ):
        return False
    gate_folder = PurePosixPath(
        manifest_relative.replace("\\", "/")
    ).parent
    normalized_evidence = {
        PurePosixPath(item.replace("\\", "/"))
        for item in evidence
        if isinstance(item, str) and item
    }
    return normalized_evidence == {gate_folder / "Entry.lean"}


def validated_local_contract_correction(
    policy: LeanGraphLocalPolicy,
    error: dict[str, Any],
    *,
    current_manifest: dict[str, Any],
    current_manifest_contract_sha256: str,
    current_component_snapshot: dict[str, str | None],
    current_formalization_check_snapshot: dict[str, str],
) -> bool:
    matches: list[str] = []
    for rule in policy.contract_correction_rules:
        if not _common_rule_match(rule, error):
            continue
        kind = rule["kind"]
        if kind == "preapplied_recipe_reorder":
            matched = _preapplied_recipe_reorder_matches(
                rule,
                error,
                current_manifest=current_manifest,
                current_manifest_contract_sha256=(
                    current_manifest_contract_sha256
                ),
                current_component_snapshot=current_component_snapshot,
            )
        elif kind == "preapplied_semantic_profile_scope":
            matched = _preapplied_semantic_profile_scope_matches(
                rule,
                error,
                current_manifest=current_manifest,
                current_manifest_contract_sha256=(
                    current_manifest_contract_sha256
                ),
                current_component_snapshot=current_component_snapshot,
            )
        elif kind == "single_check_snapshot_change":
            matched = _single_check_snapshot_change_matches(
                rule,
                error,
                current_formalization_check_snapshot,
            )
        else:
            matched = _empty_to_single_check_bootstrap_matches(
                rule,
                error,
                current_formalization_check_snapshot,
            )
        if matched:
            matches.append(rule["rule_id"])
    if len(matches) > 1:
        raise ValidationError(
            "Lean graph local correction matched multiple rules"
        )
    return len(matches) == 1


def normalize_manifestless_gate_body(
    policy: LeanGraphLocalPolicy, value: str
) -> str:
    normalized = value
    for prefix in policy.manifestless_namespace_prefixes:
        normalized = normalized.replace(prefix, "")
    return normalized
