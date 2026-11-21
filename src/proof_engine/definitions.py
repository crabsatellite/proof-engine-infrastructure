from __future__ import annotations

from collections import defaultdict
from pathlib import Path
from typing import Any

from .errors import ValidationError
from .io import normalize_hash, resolve_inside, sha256_file, sha256_json


DEFINITION_KINDS = {
    "carrier",
    "coefficient",
    "constant",
    "cutoff",
    "endpoint",
    "error",
    "function",
    "index",
    "input-inventory",
    "modulus",
    "normalization",
    "operator",
    "parameter",
    "quantifier",
    "relation",
    "residue",
    "weight",
    "other",
}
CONSUMER_TYPES = {"edge", "route", "reference", "check"}
CONTRACT_COVERAGE = "complete-input-surface"
DEFINITION_IDENTITY_FIELDS = (
    "id",
    "symbol",
    "namespace",
    "kind",
    "definition",
    "domain",
    "codomain",
    "quantifier_order",
    "dependencies",
    "aliases",
    "normalization",
    "sign",
    "endpoints",
    "multiplicity",
    "source_anchors",
)
DEFINITION_IMPORT_FIELDS = (*DEFINITION_IDENTITY_FIELDS, "claim_guard")
CLAIM_GUARD_MODES = {
    "classification",
    "count-upper-bound",
    "definition",
    "equivalence",
    "guarded-equivalence",
    "identity",
    "implication",
    "inventory",
    "level-divisor",
    "open-obligation",
}
CLAIM_GUARD_STATUSES = {"open", "proved"}
CLAIM_GUARD_FIELDS = {
    "mode",
    "proof_status",
    "nondegeneracy_conditions",
    "degenerate_branches",
    "adversarial_witnesses",
    "verification_check_ids",
    "source_reference_ids",
}
CLAIM_GUARD_OPTIONAL_FIELDS = {
    "forbidden_dependency_ids",
    "required_evidence_scope",
    "required_dependency_ids",
}
CLAIM_GUARD_EVIDENCE_SCOPES = {
    "support-only",
    "full-producer",
    "formal-full-producer",
}
CONTRACT_IDENTITY_FIELDS = (
    "id",
    "consumer",
    "inventory_definition_id",
    "definition_ids",
    "usages",
    "coverage",
)


def _nonempty_string(value: Any, label: str) -> str:
    if not isinstance(value, str) or not value.strip():
        raise ValidationError(f"{label} must be a nonempty string")
    return value


def _sorted_unique_strings(value: Any, label: str) -> list[str]:
    if not isinstance(value, list) or not all(
        isinstance(item, str) and item.strip() for item in value
    ):
        raise ValidationError(f"{label} must be a string array")
    if value != sorted(set(value)):
        raise ValidationError(f"{label} must be sorted and unique")
    return value


def definition_identity_payload(value: dict[str, Any]) -> dict[str, Any]:
    payload = {field: value.get(field) for field in DEFINITION_IDENTITY_FIELDS}
    # claim_guard was introduced after immutable definitions had already been
    # sealed.  Include it only when present so legacy identities keep their
    # exact bytes while every v2 import seals the new semantic guard.
    if value.get("claim_guard") is not None:
        payload["claim_guard"] = value["claim_guard"]
    return payload


def definition_identity_sha256(value: dict[str, Any]) -> str:
    return sha256_json(definition_identity_payload(value))


def contract_identity_payload(value: dict[str, Any]) -> dict[str, Any]:
    return {field: value.get(field) for field in CONTRACT_IDENTITY_FIELDS}


def contract_identity_sha256(value: dict[str, Any]) -> str:
    return sha256_json(contract_identity_payload(value))


def consumer_identity_payload(
    consumer_type: str,
    value: dict[str, Any],
) -> dict[str, Any]:
    if consumer_type == "edge":
        return {
            field: value.get(field)
            for field in ("id", "title", "inputs", "output", "acceptance")
        }
    if consumer_type == "route":
        return {
            field: value.get(field)
            for field in (
                "id",
                "edge_id",
                "lineage_kind",
                "predecessor_route_ids",
                "fingerprint",
            )
        }
    if consumer_type == "reference":
        return {
            field: value.get(field)
            for field in ("id", "kind", "path", "locator", "declared_taint")
        }
    if consumer_type == "check":
        return {
            field: value.get(field)
            for field in (
                "id",
                "kind",
                "command",
                "cwd",
                "required_exit_code",
                "required_stdout_regex",
                "assumptions",
            )
        }
    raise ValidationError(f"unsupported definition consumer type: {consumer_type}")


def consumer_identity_sha256(consumer_type: str, value: dict[str, Any]) -> str:
    return sha256_json(consumer_identity_payload(consumer_type, value))


def _verify_seal(
    root: Path,
    row: dict[str, Any],
    *,
    label: str,
    item_id: str,
    identity_sha256: str,
) -> None:
    seal = row.get("seal")
    if not isinstance(seal, dict):
        raise ValidationError(f"{label} {item_id} has no immutable seal")
    path_raw = _nonempty_string(seal.get("path"), f"{label} {item_id}.seal.path")
    expected = normalize_hash(
        _nonempty_string(seal.get("sha256"), f"{label} {item_id}.seal.sha256")
    )
    path = resolve_inside(root, path_raw, must_exist=True)
    actual = sha256_file(path)
    if actual != expected:
        raise ValidationError(
            f"{label} {item_id} immutable seal drift: {path_raw}; "
            f"expected {expected}, got {actual}"
        )
    from .io import load_json

    payload = load_json(path)
    if (
        not isinstance(payload, dict)
        or payload.get("schema_version") != 1
        or payload.get("kind") != label
        or payload.get("id") != item_id
        or payload.get("identity_sha256") != identity_sha256
        or payload.get("sealed_at") != row.get("sealed_at")
    ):
        raise ValidationError(f"{label} {item_id} immutable seal binds another identity")


def _validate_source_anchors(root: Path, definition_id: str, row: dict[str, Any]) -> None:
    anchors = row.get("source_anchors")
    if not isinstance(anchors, list) or not anchors:
        raise ValidationError(f"definition {definition_id} has no source anchors")
    identities: list[tuple[str, str]] = []
    for number, anchor in enumerate(anchors):
        if not isinstance(anchor, dict):
            raise ValidationError(
                f"definition {definition_id} source anchor {number} is malformed"
            )
        path_raw = _nonempty_string(
            anchor.get("path"), f"definition {definition_id} anchor {number}.path"
        )
        text = _nonempty_string(
            anchor.get("text"), f"definition {definition_id} anchor {number}.text"
        )
        _nonempty_string(
            anchor.get("locator"), f"definition {definition_id} anchor {number}.locator"
        )
        if anchor.get("occurrence_count") != 1:
            raise ValidationError(
                f"definition {definition_id} anchor {number} occurrence_count must be 1"
            )
        path = resolve_inside(root, path_raw, must_exist=True)
        if not path.is_file() or path.is_symlink():
            raise ValidationError(
                f"definition {definition_id} anchor {number} must name a regular file"
            )
        source = path.read_text(encoding=anchor.get("encoding", "utf-8"))
        count = source.count(text)
        if count != 1:
            raise ValidationError(
                f"definition {definition_id} anchor {number} count is {count}, expected 1"
            )
        identities.append((path_raw.replace("\\", "/"), text))
    if identities != sorted(set(identities)):
        raise ValidationError(
            f"definition {definition_id} source anchors must be sorted and unique"
        )


def _validate_claim_guard_structure(definition_id: str, row: dict[str, Any]) -> None:
    guard = row.get("claim_guard")
    if guard is None:
        return
    if not isinstance(guard, dict):
        raise ValidationError(f"definition {definition_id}.claim_guard must be an object")
    unexpected = sorted(
        set(guard) - CLAIM_GUARD_FIELDS - CLAIM_GUARD_OPTIONAL_FIELDS
    )
    missing = sorted(CLAIM_GUARD_FIELDS - set(guard))
    if unexpected or missing:
        raise ValidationError(
            f"definition {definition_id}.claim_guard has wrong fields; "
            f"missing={missing}, unexpected={unexpected}"
        )
    mode = guard.get("mode")
    if mode not in CLAIM_GUARD_MODES:
        raise ValidationError(f"definition {definition_id}.claim_guard has invalid mode")
    proof_status = guard.get("proof_status")
    if proof_status not in CLAIM_GUARD_STATUSES:
        raise ValidationError(
            f"definition {definition_id}.claim_guard has invalid proof_status"
        )
    required_evidence_scope = guard.get("required_evidence_scope", "support-only")
    if required_evidence_scope not in CLAIM_GUARD_EVIDENCE_SCOPES:
        raise ValidationError(
            f"definition {definition_id}.claim_guard has invalid "
            "required_evidence_scope"
        )
    conditions = _sorted_unique_strings(
        guard.get("nondegeneracy_conditions"),
        f"definition {definition_id}.claim_guard.nondegeneracy_conditions",
    )
    branches = _sorted_unique_strings(
        guard.get("degenerate_branches"),
        f"definition {definition_id}.claim_guard.degenerate_branches",
    )
    witnesses = _sorted_unique_strings(
        guard.get("adversarial_witnesses"),
        f"definition {definition_id}.claim_guard.adversarial_witnesses",
    )
    checks = _sorted_unique_strings(
        guard.get("verification_check_ids"),
        f"definition {definition_id}.claim_guard.verification_check_ids",
    )
    _sorted_unique_strings(
        guard.get("source_reference_ids"),
        f"definition {definition_id}.claim_guard.source_reference_ids",
    )
    forbidden_dependencies = _sorted_unique_strings(
        guard.get("forbidden_dependency_ids", []),
        f"definition {definition_id}.claim_guard.forbidden_dependency_ids",
    )
    required_dependencies = _sorted_unique_strings(
        guard.get("required_dependency_ids", []),
        f"definition {definition_id}.claim_guard.required_dependency_ids",
    )
    if not checks:
        raise ValidationError(
            f"definition {definition_id}.claim_guard has no verification checks"
        )
    if proof_status == "open" and mode not in {"inventory", "open-obligation"}:
        raise ValidationError(
            f"definition {definition_id} is open but claim mode {mode} is positive"
        )
    if proof_status == "proved" and mode == "open-obligation":
        raise ValidationError(
            f"definition {definition_id} proves an open-obligation claim mode"
        )
    if mode == "guarded-equivalence" and (
        not conditions or not branches or not witnesses
    ):
        raise ValidationError(
            f"definition {definition_id} guarded equivalence must declare a "
            "nondegeneracy condition, every degenerate branch, and an adversarial witness"
        )
    if mode == "equivalence" and (conditions or branches):
        raise ValidationError(
            f"definition {definition_id} unguarded equivalence declares hidden case guards"
        )
    if mode == "count-upper-bound" and not witnesses:
        raise ValidationError(
            f"definition {definition_id} count upper bound has no adversarial witness family"
        )
    if (forbidden_dependencies or required_dependencies) and mode != "inventory":
        raise ValidationError(
            f"definition {definition_id} may require or forbid dependencies only in "
            "inventory mode"
        )


def _validate_definition_claim_guards(
    root: Path,
    definitions: dict[str, dict[str, Any]],
    *,
    references: dict[str, dict[str, Any]],
    checks: dict[str, dict[str, Any]],
    require_output_bindings: bool,
    definition_ids: set[str] | None = None,
    revoked_definition_ids: set[str] | None = None,
    revoked_reference_ids: set[str] | None = None,
) -> None:
    revoked = revoked_definition_ids or set()
    revoked_references = revoked_reference_ids or set()
    selected = definitions if definition_ids is None else {
        definition_id: definitions[definition_id]
        for definition_id in sorted(definition_ids)
    }
    for definition_id, row in selected.items():
        guard = row.get("claim_guard")
        if guard is None:
            continue
        _validate_claim_guard_structure(definition_id, row)
        if definition_id in revoked:
            # Revocation preserves the sealed historical identity but removes
            # every positive consumer.  Its former checker/reference map may
            # therefore be retired or deleted without keeping false evidence
            # live merely to validate a quarantined definition.
            continue
        check_ids = guard["verification_check_ids"]
        reference_ids = guard["source_reference_ids"]
        forbidden_dependencies = guard.get("forbidden_dependency_ids", [])
        required_dependencies = guard.get("required_dependency_ids", [])
        unknown_forbidden = sorted(set(forbidden_dependencies) - set(definitions))
        if unknown_forbidden:
            raise ValidationError(
                f"definition {definition_id}.claim_guard has unknown forbidden "
                "dependencies: " + ", ".join(unknown_forbidden)
            )
        unknown_required = sorted(set(required_dependencies) - set(definitions))
        if unknown_required:
            raise ValidationError(
                f"definition {definition_id}.claim_guard has unknown required "
                "dependencies: " + ", ".join(unknown_required)
            )
        dependency_closure = _dependency_closure(definition_id, definitions)
        missing_required = sorted(set(required_dependencies) - dependency_closure)
        if missing_required:
            raise ValidationError(
                f"definition {definition_id} inventory closure omits required "
                "dependencies: " + ", ".join(missing_required)
            )
        forbidden_in_closure = sorted(
            set(forbidden_dependencies)
            & dependency_closure
        )
        if forbidden_in_closure:
            raise ValidationError(
                f"definition {definition_id} inventory closure contains forbidden "
                "dependencies: " + ", ".join(forbidden_in_closure)
            )
        unknown_checks = sorted(set(check_ids) - set(checks))
        unknown_references = sorted(set(reference_ids) - set(references))
        if unknown_checks:
            raise ValidationError(
                f"definition {definition_id}.claim_guard has unknown checks: "
                + ", ".join(unknown_checks)
            )
        if unknown_references:
            raise ValidationError(
                f"definition {definition_id}.claim_guard has unknown references: "
                + ", ".join(unknown_references)
            )
        consumed_revoked_references = sorted(
            revoked_references & set(reference_ids)
        )
        if consumed_revoked_references:
            raise ValidationError(
                f"definition {definition_id}.claim_guard consumes revoked references: "
                + ", ".join(consumed_revoked_references)
            )
        proof_status = guard["proof_status"]
        required_evidence_scope = guard.get(
            "required_evidence_scope", "support-only"
        )
        output_checks: list[str] = []
        for check_id in check_ids:
            outputs = checks[check_id].get("analytic_output_definition_ids", [])
            if not isinstance(outputs, list) or not all(
                isinstance(value, str) and value for value in outputs
            ):
                raise ValidationError(
                    f"check {check_id}.analytic_output_definition_ids is malformed"
                )
            if proof_status == "open" and definition_id in outputs:
                raise ValidationError(
                    f"open definition {definition_id} is falsely declared as analytic output "
                    f"of {check_id}"
                )
            if definition_id in outputs:
                output_checks.append(check_id)
        if (
            require_output_bindings
            and proof_status == "proved"
            and not output_checks
        ):
            raise ValidationError(
                f"proved definition {definition_id} is not an analytic output of "
                "any claim-guard check"
            )
        # An import may intentionally create a proved definition before its
        # output binding is attached.  Once any claim-guard check already
        # declares this definition as an output, however, its evidence scope
        # is no longer provisional: reject a script/full-producer binding that
        # is being sealed as formal-full-producer (and analogous scope drift)
        # at the import boundary rather than leaving an immutable invalid row
        # for the later project check to discover.
        if (
            proof_status == "proved"
            and required_evidence_scope != "support-only"
            and output_checks
        ):
            qualifying_checks = [
                check_id
                for check_id in output_checks
                if checks[check_id].get("analytic_output_evidence_scope")
                == "full-producer"
                and (
                    required_evidence_scope == "full-producer"
                    or checks[check_id].get("kind") == "formalization"
                )
            ]
            if not qualifying_checks:
                qualifier = (
                    "formalization full-producer"
                    if required_evidence_scope == "formal-full-producer"
                    else "full-producer"
                )
                raise ValidationError(
                    f"proved definition {definition_id} requires {qualifier} "
                    "analytic output evidence"
                )
        for reference_id in reference_ids:
            reference = references[reference_id]
            reference_path = _nonempty_string(
                reference.get("path"), f"reference {reference_id}.path"
            ).replace("\\", "/")
            reference_sha = normalize_hash(
                _nonempty_string(reference.get("sha256"), f"reference {reference_id}.sha256")
            )
            covered = False
            for check_id in check_ids:
                for pin in checks[check_id].get("inputs", []):
                    if not isinstance(pin, dict):
                        continue
                    path_raw = str(pin.get("path", "")).replace("\\", "/")
                    sha_raw = str(pin.get("sha256", ""))
                    if path_raw == reference_path and normalize_hash(sha_raw) == reference_sha:
                        covered = True
                        break
                if covered:
                    break
            if not covered:
                raise ValidationError(
                    f"definition {definition_id}.claim_guard reference {reference_id} "
                    "is not hash-pinned by any verification check"
                )


def definition_claim_guard_check_ids(
    definitions: dict[str, dict[str, Any]],
    *,
    revoked_definition_ids: set[str] | None = None,
) -> set[str]:
    """Return every checker that makes a sealed claim guard meaningful."""

    revoked = revoked_definition_ids or set()
    return {
        check_id
        for definition_id, row in definitions.items()
        if definition_id not in revoked
        for guard in [row.get("claim_guard")]
        if isinstance(guard, dict)
        for check_id in guard.get("verification_check_ids", [])
        if isinstance(check_id, str) and check_id
    }


def _validate_definition_content(
    root: Path,
    row: dict[str, Any],
    *,
    verify_source_anchors: bool = True,
) -> str:
    definition_id = _nonempty_string(row.get("id"), "definition.id")
    for field in (
        "symbol",
        "namespace",
        "definition",
        "domain",
        "codomain",
        "normalization",
        "sign",
        "endpoints",
        "multiplicity",
        "sealed_at",
    ):
        _nonempty_string(row.get(field), f"definition {definition_id}.{field}")
    if row.get("kind") not in DEFINITION_KINDS:
        raise ValidationError(f"definition {definition_id} has invalid kind")
    _sorted_unique_strings(row.get("dependencies"), f"definition {definition_id}.dependencies")
    _sorted_unique_strings(row.get("aliases"), f"definition {definition_id}.aliases")
    quantifiers = row.get("quantifier_order")
    if not isinstance(quantifiers, list) or not all(
        isinstance(item, str) and item.strip() for item in quantifiers
    ):
        raise ValidationError(
            f"definition {definition_id}.quantifier_order must be a string array"
        )
    if verify_source_anchors:
        _validate_source_anchors(root, definition_id, row)
    _validate_claim_guard_structure(definition_id, row)
    return definition_id


def _validate_definition_row(
    root: Path,
    row: dict[str, Any],
    *,
    verify_source_anchors: bool = True,
) -> None:
    definition_id = _validate_definition_content(
        root, row, verify_source_anchors=verify_source_anchors
    )
    expected = definition_identity_sha256(row)
    if row.get("identity_sha256") != expected:
        raise ValidationError(
            f"definition {definition_id} immutable identity drift: "
            f"expected {row.get('identity_sha256')}, got {expected}"
        )
    _verify_seal(
        root,
        row,
        label="definition-seal",
        item_id=definition_id,
        identity_sha256=expected,
    )


def _dependency_closure(
    definition_id: str,
    definitions: dict[str, dict[str, Any]],
) -> set[str]:
    result: set[str] = set()
    stack = [definition_id]
    while stack:
        current = stack.pop()
        if current in result:
            continue
        result.add(current)
        stack.extend(definitions[current]["dependencies"])
    return result


def _validate_definition_graph(definitions: dict[str, dict[str, Any]]) -> None:
    symbols: dict[tuple[str, str], str] = {}
    adjacency: dict[str, list[str]] = {}
    for definition_id, row in definitions.items():
        key = (row["namespace"], row["symbol"])
        if key in symbols:
            raise ValidationError(
                "duplicate definition symbol in one namespace: "
                f"{row['namespace']}::{row['symbol']} ({symbols[key]}, {definition_id})"
            )
        symbols[key] = definition_id
        unknown = [item for item in row["dependencies"] if item not in definitions]
        if unknown:
            raise ValidationError(
                f"definition {definition_id} has unknown dependencies: {', '.join(unknown)}"
            )
        if definition_id in row["dependencies"]:
            raise ValidationError(f"definition {definition_id} depends on itself")
        adjacency[definition_id] = row["dependencies"]

    colours = {definition_id: 0 for definition_id in definitions}

    def visit(definition_id: str) -> None:
        colours[definition_id] = 1
        for dependency in adjacency[definition_id]:
            if colours[dependency] == 1:
                raise ValidationError(
                    f"definition dependency graph contains a cycle through {dependency}"
                )
            if colours[dependency] == 0:
                visit(dependency)
        colours[definition_id] = 2

    for definition_id in definitions:
        if colours[definition_id] == 0:
            visit(definition_id)


def _consumer_registries(
    *,
    graph: dict[str, Any],
    routes: dict[str, dict[str, Any]],
    references: dict[str, dict[str, Any]],
    checks: dict[str, dict[str, Any]],
) -> dict[str, dict[str, dict[str, Any]]]:
    return {
        "edge": {
            row["id"]: row for row in graph.get("edges", []) if isinstance(row, dict)
        },
        "route": routes,
        "reference": references,
        "check": checks,
    }


def _validate_contract_content(
    row: dict[str, Any],
    *,
    definitions: dict[str, dict[str, Any]],
    consumers: dict[str, dict[str, dict[str, Any]]],
) -> str:
    contract_id = _nonempty_string(row.get("id"), "definition contract.id")
    consumer = row.get("consumer")
    if not isinstance(consumer, dict):
        raise ValidationError(f"definition contract {contract_id}.consumer is malformed")
    consumer_type = consumer.get("type")
    consumer_id = consumer.get("id")
    if consumer_type not in CONSUMER_TYPES:
        raise ValidationError(f"definition contract {contract_id} has invalid consumer type")
    _nonempty_string(consumer_id, f"definition contract {contract_id}.consumer.id")
    current = consumers[consumer_type].get(consumer_id)
    if current is None:
        raise ValidationError(
            f"definition contract {contract_id} has unknown {consumer_type} {consumer_id}"
        )
    current_sha = consumer_identity_sha256(consumer_type, current)
    if consumer.get("sha256") != current_sha:
        supersessions = current.get("definition_contract_supersessions", [])
        if not isinstance(supersessions, list):
            raise ValidationError(
                f"definition contract {contract_id} consumer supersessions are malformed"
            )
        matches = [
            item
            for item in supersessions
            if isinstance(item, dict) and item.get("contract_id") == contract_id
        ]
        if len(matches) != 1:
            raise ValidationError(
                f"definition contract {contract_id} consumer identity drift: "
                f"expected {consumer.get('sha256')}, got {current_sha}"
            )
        supersession = matches[0]
        correction_id = supersession.get("correction_definition_id")
        if (
            supersession.get("superseded_consumer_sha256") != consumer.get("sha256")
            or supersession.get("replacement_consumer_sha256") != current_sha
            or not isinstance(correction_id, str)
            or correction_id not in definitions
        ):
            raise ValidationError(
                f"definition contract {contract_id} has an invalid consumer supersession"
            )
        correction_closure = _dependency_closure(correction_id, definitions)
        inventory_id = row.get("inventory_definition_id")
        if inventory_id not in correction_closure:
            raise ValidationError(
                f"definition contract {contract_id} correction {correction_id} "
                f"does not consume superseded inventory {inventory_id}"
            )
    inventory_id = _nonempty_string(
        row.get("inventory_definition_id"),
        f"definition contract {contract_id}.inventory_definition_id",
    )
    if inventory_id not in definitions:
        raise ValidationError(
            f"definition contract {contract_id} has unknown inventory {inventory_id}"
        )
    if definitions[inventory_id]["kind"] != "input-inventory":
        raise ValidationError(
            f"definition contract {contract_id} inventory is not input-inventory"
        )
    definition_ids = _sorted_unique_strings(
        row.get("definition_ids"), f"definition contract {contract_id}.definition_ids"
    )
    expected_ids = sorted(_dependency_closure(inventory_id, definitions))
    if definition_ids != expected_ids:
        missing = sorted(set(expected_ids) - set(definition_ids))
        extra = sorted(set(definition_ids) - set(expected_ids))
        raise ValidationError(
            f"definition contract {contract_id} does not exactly cover inventory closure; "
            f"missing={missing}, extra={extra}"
        )
    usages = row.get("usages")
    if not isinstance(usages, list):
        raise ValidationError(f"definition contract {contract_id}.usages must be an array")
    usage_ids: list[str] = []
    for number, usage in enumerate(usages):
        if not isinstance(usage, dict):
            raise ValidationError(
                f"definition contract {contract_id} usage {number} is malformed"
            )
        usage_id = _nonempty_string(
            usage.get("definition_id"),
            f"definition contract {contract_id} usage {number}.definition_id",
        )
        for field in ("role", "transport", "note"):
            _nonempty_string(
                usage.get(field),
                f"definition contract {contract_id} usage {usage_id}.{field}",
            )
        usage_ids.append(usage_id)
    if usage_ids != definition_ids:
        raise ValidationError(
            f"definition contract {contract_id} usages must exactly follow definition_ids"
        )
    if row.get("coverage") != CONTRACT_COVERAGE:
        raise ValidationError(
            f"definition contract {contract_id}.coverage must be {CONTRACT_COVERAGE}"
        )
    _nonempty_string(row.get("sealed_at"), f"definition contract {contract_id}.sealed_at")
    return contract_id


def _validate_contract_row(
    root: Path,
    row: dict[str, Any],
    *,
    definitions: dict[str, dict[str, Any]],
    consumers: dict[str, dict[str, dict[str, Any]]],
) -> None:
    contract_id = _validate_contract_content(
        row, definitions=definitions, consumers=consumers
    )
    expected = contract_identity_sha256(row)
    if row.get("identity_sha256") != expected:
        raise ValidationError(
            f"definition contract {contract_id} immutable identity drift: "
            f"expected {row.get('identity_sha256')}, got {expected}"
        )
    _verify_seal(
        root,
        row,
        label="definition-contract-seal",
        item_id=contract_id,
        identity_sha256=expected,
    )


def definition_gate_policy(policy: dict[str, Any]) -> dict[str, Any]:
    raw = policy.get("definition_gate_policy", {"mode": "enforce"})
    if not isinstance(raw, dict):
        raise ValidationError("policy.definition_gate_policy must be an object")
    mode = raw.get("mode", "enforce")
    if mode not in {"off", "audit", "enforce"}:
        raise ValidationError(
            "policy.definition_gate_policy.mode must be off, audit, or enforce"
        )
    edge_statuses = _sorted_unique_strings(
        raw.get("required_edge_statuses", ["candidate", "earned"]),
        "policy.definition_gate_policy.required_edge_statuses",
    )
    route_statuses = _sorted_unique_strings(
        raw.get("required_route_statuses", ["candidate", "earned"]),
        "policy.definition_gate_policy.required_route_statuses",
    )
    valid_statuses = {"active", "candidate", "earned", "retired", "unclaimed", "superseded"}
    if not set(edge_statuses).issubset(valid_statuses):
        raise ValidationError("definition gate has invalid required edge status")
    if not set(route_statuses).issubset(valid_statuses):
        raise ValidationError("definition gate has invalid required route status")
    route_dependency_guards_raw = raw.get("route_dependency_guards", [])
    if not isinstance(route_dependency_guards_raw, list):
        raise ValidationError(
            "policy.definition_gate_policy.route_dependency_guards must be an array"
        )
    route_dependency_guards: list[dict[str, Any]] = []
    guard_ids: list[str] = []
    for number, guard in enumerate(route_dependency_guards_raw, start=1):
        label = (
            "policy.definition_gate_policy.route_dependency_guards"
            f"[{number}]"
        )
        if not isinstance(guard, dict):
            raise ValidationError(f"{label} must be an object")
        unexpected = sorted(
            set(guard)
            - {
                "id",
                "edge_ids",
                "route_statuses",
                "required_definition_ids",
                "forbidden_definition_ids",
                "when_any_definition_ids",
            }
        )
        if unexpected:
            raise ValidationError(
                f"{label} has unexpected fields: {', '.join(unexpected)}"
            )
        guard_id = _nonempty_string(guard.get("id"), f"{label}.id")
        guard_ids.append(guard_id)
        guarded_edge_ids = _sorted_unique_strings(
            guard.get("edge_ids"), f"{label}.edge_ids"
        )
        guarded_statuses = _sorted_unique_strings(
            guard.get("route_statuses"), f"{label}.route_statuses"
        )
        if not set(guarded_statuses).issubset(valid_statuses):
            raise ValidationError(f"{label} has invalid route status")
        required_definition_ids = _sorted_unique_strings(
            guard.get("required_definition_ids", []),
            f"{label}.required_definition_ids",
        )
        forbidden_definition_ids = _sorted_unique_strings(
            guard.get("forbidden_definition_ids", []),
            f"{label}.forbidden_definition_ids",
        )
        when_any_definition_ids = _sorted_unique_strings(
            guard.get("when_any_definition_ids", []),
            f"{label}.when_any_definition_ids",
        )
        if (
            not guarded_edge_ids
            or not guarded_statuses
            or not (required_definition_ids or forbidden_definition_ids)
        ):
            raise ValidationError(
                f"{label} edge_ids and route_statuses must be nonempty, and at "
                "least one required or forbidden definition must be declared"
            )
        route_dependency_guards.append(
            {
                "id": guard_id,
                "edge_ids": guarded_edge_ids,
                "route_statuses": guarded_statuses,
                "required_definition_ids": required_definition_ids,
                "forbidden_definition_ids": forbidden_definition_ids,
                "when_any_definition_ids": when_any_definition_ids,
            }
        )
    if guard_ids != sorted(set(guard_ids)):
        raise ValidationError(
            "policy.definition_gate_policy.route_dependency_guards ids must be "
            "sorted and unique"
        )
    return {
        "mode": mode,
        "revoked_edge_ids": _sorted_unique_strings(
            raw.get("revoked_edge_ids", []),
            "policy.definition_gate_policy.revoked_edge_ids",
        ),
        "revoked_definition_ids": _sorted_unique_strings(
            raw.get("revoked_definition_ids", []),
            "policy.definition_gate_policy.revoked_definition_ids",
        ),
        "revoked_contract_ids": _sorted_unique_strings(
            raw.get("revoked_contract_ids", []),
            "policy.definition_gate_policy.revoked_contract_ids",
        ),
        "revoked_reference_ids": _sorted_unique_strings(
            raw.get("revoked_reference_ids", []),
            "policy.definition_gate_policy.revoked_reference_ids",
        ),
        "required_edge_statuses": edge_statuses,
        "required_route_statuses": route_statuses,
        "required_edge_ids": _sorted_unique_strings(
            raw.get("required_edge_ids", []),
            "policy.definition_gate_policy.required_edge_ids",
        ),
        "required_route_ids": _sorted_unique_strings(
            raw.get("required_route_ids", []),
            "policy.definition_gate_policy.required_route_ids",
        ),
        "required_route_edge_ids": _sorted_unique_strings(
            raw.get("required_route_edge_ids", []),
            "policy.definition_gate_policy.required_route_edge_ids",
        ),
        "required_reference_ids": _sorted_unique_strings(
            raw.get("required_reference_ids", []),
            "policy.definition_gate_policy.required_reference_ids",
        ),
        "required_check_ids": _sorted_unique_strings(
            raw.get("required_check_ids", []),
            "policy.definition_gate_policy.required_check_ids",
        ),
        "route_dependency_guards": route_dependency_guards,
    }


def validate_definition_registry(
    root: Path,
    payload: Any,
    *,
    graph: dict[str, Any],
    routes: dict[str, dict[str, Any]],
    references: dict[str, dict[str, Any]],
    checks: dict[str, dict[str, Any]],
    policy: dict[str, Any],
    prospective_edge: str | None = None,
) -> tuple[dict[str, dict[str, Any]], dict[str, dict[str, Any]], list[str]]:
    if not isinstance(payload, dict) or payload.get("schema_version") != 1:
        raise ValidationError("definitions.json schema_version must be 1")
    rows = payload.get("definitions")
    contract_rows = payload.get("contracts")
    if not isinstance(rows, list) or not isinstance(contract_rows, list):
        raise ValidationError("definitions.json definitions/contracts must be arrays")
    gate_policy = definition_gate_policy(policy)
    revoked_definitions = set(gate_policy["revoked_definition_ids"])
    definitions: dict[str, dict[str, Any]] = {}
    for number, row in enumerate(rows):
        if not isinstance(row, dict):
            raise ValidationError(f"definitions[{number}] must be an object")
        _validate_definition_row(
            root,
            row,
            verify_source_anchors=row.get("id") not in revoked_definitions,
        )
        if row["id"] in definitions:
            raise ValidationError(f"duplicate definition id: {row['id']}")
        definitions[row["id"]] = row
    _validate_definition_graph(definitions)
    edges = {edge["id"]: edge for edge in graph["edges"]}
    revoked_edges = set(gate_policy["revoked_edge_ids"])
    revoked_contracts = set(gate_policy["revoked_contract_ids"])
    revoked_references = set(gate_policy["revoked_reference_ids"])
    unknown_revoked_edges = sorted(revoked_edges - set(edges))
    if unknown_revoked_edges:
        raise ValidationError(
            "definition gate revokes unknown edges: "
            + ", ".join(unknown_revoked_edges)
        )
    unknown_revoked = sorted(revoked_definitions - set(definitions))
    if unknown_revoked:
        raise ValidationError(
            "definition gate revokes unknown definitions: "
            + ", ".join(unknown_revoked)
        )
    unknown_revoked_references = sorted(revoked_references - set(references))
    if unknown_revoked_references:
        raise ValidationError(
            "definition gate revokes unknown references: "
            + ", ".join(unknown_revoked_references)
        )
    _validate_definition_claim_guards(
        root,
        definitions,
        references=references,
        checks=checks,
        require_output_bindings=True,
        revoked_definition_ids=revoked_definitions,
        revoked_reference_ids=revoked_references,
    )
    consumers = _consumer_registries(
        graph=graph,
        routes=routes,
        references=references,
        checks=checks,
    )
    contracts: dict[str, dict[str, Any]] = {}
    by_consumer: dict[tuple[str, str], list[str]] = defaultdict(list)
    seen_contract_ids: set[str] = set()
    for number, row in enumerate(contract_rows):
        if not isinstance(row, dict):
            raise ValidationError(f"definition contracts[{number}] must be an object")
        contract_id = _nonempty_string(
            row.get("id"), f"definition contracts[{number}].id"
        )
        if contract_id in seen_contract_ids:
            raise ValidationError(f"duplicate definition contract id: {contract_id}")
        seen_contract_ids.add(contract_id)
        if contract_id in revoked_contracts:
            continue
        _validate_contract_row(
            root, row, definitions=definitions, consumers=consumers
        )
        contracts[row["id"]] = row
        key = (row["consumer"]["type"], row["consumer"]["id"])
        by_consumer[key].append(row["id"])
    unknown_revoked_contracts = sorted(revoked_contracts - seen_contract_ids)
    if unknown_revoked_contracts:
        raise ValidationError(
            "definition gate revokes unknown contracts: "
            + ", ".join(unknown_revoked_contracts)
        )
    duplicate_inventories: list[tuple[str, str]] = []
    for key, contract_ids in by_consumer.items():
        inventory_ids = [
            contracts[contract_id]["inventory_definition_id"]
            for contract_id in contract_ids
        ]
        if len(inventory_ids) != len(set(inventory_ids)):
            duplicate_inventories.append(key)
    if duplicate_inventories:
        raise ValidationError(
            "one consumer may have multiple facet contracts, but each inventory must "
            "be unique: "
            + ", ".join(
                f"{kind}:{item_id}" for kind, item_id in duplicate_inventories
            )
        )

    required: set[tuple[str, str]] = set()
    edges = consumers["edge"]
    for edge_id in gate_policy["required_edge_ids"]:
        if edge_id not in edges:
            raise ValidationError(f"definition gate requires unknown edge {edge_id}")
        required.add(("edge", edge_id))
    for edge_id, edge in edges.items():
        if edge.get("status") in gate_policy["required_edge_statuses"]:
            required.add(("edge", edge_id))
    route_items = consumers["route"]
    for route_id in gate_policy["required_route_ids"]:
        if route_id not in route_items:
            raise ValidationError(f"definition gate requires unknown route {route_id}")
        required.add(("route", route_id))
    for route_id, route in route_items.items():
        if route.get("status") in gate_policy["required_route_statuses"]:
            required.add(("route", route_id))
        if (
            route.get("edge_id") in gate_policy["required_route_edge_ids"]
            and route.get("status") not in {"retired", "superseded"}
        ):
            required.add(("route", route_id))
    unknown_route_edges = sorted(
        set(gate_policy["required_route_edge_ids"]) - set(edges)
    )
    if unknown_route_edges:
        raise ValidationError(
            "definition gate requires routes on unknown edges: "
            + ", ".join(unknown_route_edges)
        )
    dependency_guard_issues: list[str] = []
    revoked_edge_issues = sorted(
        edge_id
        for edge_id in revoked_edges
        if edges[edge_id].get("status") in {"active", "candidate", "earned"}
        or edge_id == prospective_edge
    )
    for route_id, route in route_items.items():
        if route.get("status") not in {"active", "candidate", "earned"}:
            continue
        covered_definitions = {
            definition_id
            for contract_id in by_consumer.get(("route", route_id), [])
            for definition_id in contracts[contract_id]["definition_ids"]
        }
        consumed_revoked = sorted(revoked_definitions & covered_definitions)
        if consumed_revoked:
            dependency_guard_issues.append(
                f"REVOKED-DEFINITIONS:{route_id} contains revoked "
                + ", ".join(consumed_revoked)
            )
    for guard in gate_policy["route_dependency_guards"]:
        unknown_edges = sorted(set(guard["edge_ids"]) - set(edges))
        if unknown_edges:
            raise ValidationError(
                f"definition route dependency guard {guard['id']} references unknown "
                "edges: " + ", ".join(unknown_edges)
            )
        unknown_definitions = sorted(
            (
                set(guard["required_definition_ids"])
                | set(guard["forbidden_definition_ids"])
                | set(guard["when_any_definition_ids"])
            )
            - set(definitions)
        )
        if unknown_definitions:
            raise ValidationError(
                f"definition route dependency guard {guard['id']} references unknown "
                "definitions: " + ", ".join(unknown_definitions)
            )
        guarded_edges = set(guard["edge_ids"])
        guarded_statuses = set(guard["route_statuses"])
        required_definitions = set(guard["required_definition_ids"])
        forbidden_definitions = set(guard["forbidden_definition_ids"])
        for route_id, route in route_items.items():
            if (
                route.get("edge_id") not in guarded_edges
                or route.get("status") not in guarded_statuses
            ):
                continue
            covered_definitions = {
                definition_id
                for contract_id in by_consumer.get(("route", route_id), [])
                for definition_id in contracts[contract_id]["definition_ids"]
            }
            triggers = set(guard["when_any_definition_ids"])
            if triggers and triggers.isdisjoint(covered_definitions):
                continue
            missing_definitions = sorted(
                required_definitions - covered_definitions
            )
            if missing_definitions:
                dependency_guard_issues.append(
                    f"{guard['id']}:{route_id} missing "
                    + ", ".join(missing_definitions)
                )
            present_forbidden = sorted(
                forbidden_definitions & covered_definitions
            )
            if present_forbidden:
                dependency_guard_issues.append(
                    f"{guard['id']}:{route_id} contains forbidden "
                    + ", ".join(present_forbidden)
                )
    for reference_id in gate_policy["required_reference_ids"]:
        if reference_id not in consumers["reference"]:
            raise ValidationError(
                f"definition gate requires unknown reference {reference_id}"
            )
        required.add(("reference", reference_id))
    for check_id in gate_policy["required_check_ids"]:
        if check_id not in consumers["check"]:
            raise ValidationError(f"definition gate requires unknown check {check_id}")
        required.add(("check", check_id))
    missing = sorted(required - set(by_consumer))
    notes: list[str] = []
    if missing and gate_policy["mode"] == "enforce":
        raise ValidationError(
            "definition gate has ungated consumers: "
            + ", ".join(f"{kind}:{item_id}" for kind, item_id in missing)
        )
    if dependency_guard_issues and gate_policy["mode"] == "enforce":
        raise ValidationError(
            "definition route dependency guard failed: "
            + "; ".join(dependency_guard_issues)
        )
    if revoked_edge_issues and gate_policy["mode"] == "enforce":
        raise ValidationError(
            "definition revoked edge lifecycle guard failed: "
            + ", ".join(revoked_edge_issues)
        )
    if gate_policy["mode"] == "audit" and missing:
        notes.append(
            "definition gate audit: ungated consumers "
            + ", ".join(f"{kind}:{item_id}" for kind, item_id in missing)
        )
    if gate_policy["mode"] == "audit" and dependency_guard_issues:
        notes.append(
            "definition route dependency guard audit: "
            + "; ".join(dependency_guard_issues)
        )
    if gate_policy["mode"] == "audit" and revoked_edge_issues:
        notes.append(
            "definition revoked edge lifecycle guard audit: "
            + ", ".join(revoked_edge_issues)
        )
    if gate_policy["mode"] != "off":
        notes.append(
            "definition gate passed: "
            f"{len(definitions)} immutable definitions, "
            f"{len(contracts)} complete consumer contracts, "
            f"{len(gate_policy['route_dependency_guards'])} route dependency guards"
        )
    else:
        notes.append("definition gate: off")
    return definitions, contracts, notes
