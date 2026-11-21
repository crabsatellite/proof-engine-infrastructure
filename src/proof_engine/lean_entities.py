from __future__ import annotations

import json
import re
from collections import defaultdict, deque
from datetime import datetime
from pathlib import Path
from typing import Any

from .errors import ValidationError
from .io import (
    canonical_bytes,
    load_json,
    load_json_stable,
    project_relative,
    resolve_inside,
    sha256_bytes,
    sha256_file,
)
from .lean_artifacts import validate_kernel_receipt_contract


GATE_KINDS = {"atomic", "composite", "existing-producer", "expansion"}
_FILE_DIGEST_CACHE: dict[tuple[str, int, int], str] = {}
ATOMIC_OPERATION_KINDS = {
    "algebra",
    "apply",
    "composition",
    "definition",
    "finite-assembly",
    "mechanical-assembly",
    "rewrite",
    "specialize",
    "transport",
}
STRUCTURED_SIDE_CONDITION_DISCHARGERS = {"arithmetic", "definitional"}
UNRESOLVED_PROOF_PHRASES = {
    "already paid",
    "apply the corresponding",
    "apply the printed",
    "corresponding estimate",
    "discharge the remaining",
    "published estimate",
    "routine",
    "similarly",
    "standard argument",
}

ATOMICITY_ATTESTATION_PROTOCOL_VERSION = 1
ATOMICITY_ATTESTATION_REVIEW_MODE = "adversarial-fresh-agent"
ATOMICITY_ATTESTATION_STATEMENT = (
    "I have adversarially reviewed this gate as a fresh implementer. Every "
    "mathematical action, exact variable instantiation, side condition, output "
    "type, and required existing declaration is explicit. A fresh agent can "
    "implement the gate from the frozen workcard without rereading the paper or "
    "searching the repository. If this statement becomes false, the gate must "
    "be demoted to expansion before editing or building Lean source."
)
COMMON_ATOMICITY_CLAIMS = {
    "all_side_conditions_bound",
    "exact_target_signature_resolved",
    "explicit_variable_instantiations_complete",
    "fresh_agent_can_implement_from_workcard",
    "no_hidden_semantic_subgoals",
    "no_paper_reread_required",
    "no_repository_search_required",
    "no_wrapper_only_restatement",
}
ATOMIC_ONLY_ATOMICITY_CLAIMS = {
    "all_basis_signatures_pinned",
    "single_mathematical_action",
}
COMPOSITE_ONLY_ATOMICITY_CLAIMS = {
    "all_mathematical_subgoals_are_dependencies",
    "mechanical_assembly_only",
}
EXISTING_PRODUCER_ATTESTATION_STATEMENT = (
    "I have adversarially reviewed this semantic leaf as direct existing "
    "producer evidence. The original premise-free theorem, its exact type, "
    "semantic components, declaration hash, root reachability, and formalization "
    "check are pinned. No local Gate or theorem wrapper is present or credited "
    "as new mathematical work."
)
EXISTING_PRODUCER_CLAIMS = {
    "exact_existing_declaration_pinned",
    "exact_target_signature_resolved",
    "formalization_check_pinned",
    "no_local_wrapper",
    "premise_free_original_producer",
    "root_reachable_original_producer",
    "semantic_components_bound",
}
ATOMICITY_REVIEW_FIELDS = {
    "black_box_audit",
    "failure_probe",
    "fresh_agent_simulation",
}
_ATOMICITY_REVIEW_VERDICT_PATTERN = re.compile(
    r"(?im)^\s*(?:[-*]\s*)?(?:verdict|result)\s*:\s*"
    r"(?:\*\*)?\s*(pass|passed|fail|failed|reject|rejected)\b"
)
_ATOMICITY_REVIEW_DECISIVE_INVALID_PATTERN = re.compile(
    r"(?is)\b(?:current|live|reviewed|proposed|corrected)\b.{0,160}?"
    r"\b(?:is|remains|still)\s+(?:semantically\s+)?invalid\b"
)
_ATOMICITY_REVIEW_HISTORICAL_VERDICT_SCOPE_PATTERN = re.compile(
    r"(?is)\b(?:for|on)\s+(?:the\s+)?(?:prior|previous|previously\s+attested|old|superseded)\b"
    r".{0,96}?\b(?:manifest(?:\s+bytes)?|contract|attestation)\b"
)
VAGUE_INSTANTIATION_PHRASES = {
    "as appropriate",
    "corresponding variable",
    "identically named variable",
    "identically named variables",
    "obvious instantiation",
}
SEMANTIC_COMPONENT_ROLES = {
    "bound",
    "carrier",
    "coefficient",
    "constraint",
    "kernel",
    "measure",
    "normalization",
    "object",
    "quantification",
    "scope",
    "target",
    "transport",
}
GATE_OUTPUT_EVIDENCE_KINDS = {
    "gate-output-definition",
    "gate-output-theorem",
}


def _allow_proof_closure_empty_basis_bootstrap(
    *,
    proposal_claim_mode: str | None,
    proposal_entity_id: str | None,
    focus_entity_id: str | None,
    manifest_entity_id: str,
    gate_kind: str,
    dependencies: list[str],
    assembly_basis: list[Any],
    foundation_declarations: list[str],
) -> bool:
    """Allow one proposal-only correction scan to discover its missing basis."""

    return bool(
        proposal_claim_mode == "correction"
        and proposal_entity_id is not None
        and proposal_entity_id == focus_entity_id == manifest_entity_id
        and gate_kind == "atomic"
        and dependencies == []
        and assembly_basis == []
        and foundation_declarations == []
    )


def _allow_focused_proof_closure_correction_quarantine(
    *,
    entity_state: str,
    entity_id: str,
    focus_entity_id: str | None,
    proposal_entity_id: str | None,
    proposal_claim_mode: str | None,
    validated_attestation_baseline_entity_ids: set[str],
) -> bool:
    """Suppress only the generic quarantine after the exact bridge validated."""

    return bool(
        entity_state == "needs-correction"
        and proposal_claim_mode == "correction"
        and proposal_entity_id is not None
        and proposal_entity_id == focus_entity_id == entity_id
        and entity_id in validated_attestation_baseline_entity_ids
    )


def _allow_proof_closure_empty_recipe_bootstrap(
    *,
    proposal_claim_mode: str | None,
    proposal_entity_id: str | None,
    focus_entity_id: str | None,
    manifest_entity_id: str,
    gate_kind: str,
    dependencies: list[str],
    assembly_basis: list[Any],
    foundation_declarations: list[str],
    recipe: Any,
    legacy_string_side_conditions_reviewed: bool,
) -> bool:
    """Recognize one fully named proposal skeleton missing only uses/bindings."""

    if not _allow_proof_closure_empty_basis_bootstrap(
        proposal_claim_mode=proposal_claim_mode,
        proposal_entity_id=proposal_entity_id,
        focus_entity_id=focus_entity_id,
        manifest_entity_id=manifest_entity_id,
        gate_kind=gate_kind,
        dependencies=dependencies,
        assembly_basis=assembly_basis,
        foundation_declarations=foundation_declarations,
    ) or not isinstance(recipe, list) or len(recipe) != 1:
        return False
    step = recipe[0]
    if not isinstance(step, dict):
        return False
    required_text_fields = (
        "id",
        "operation",
        "operation_kind",
        "transformation",
        "output",
        "output_type",
        "produces",
        "reference_id",
    )
    output_component_ids = step.get("output_component_ids")
    side_conditions = step.get("side_conditions")
    recipe_text = " ".join(
        str(step.get(field, ""))
        for field in ("operation", "transformation", "output")
    )
    return bool(
        all(
            isinstance(step.get(field), str) and step[field]
            for field in required_text_fields
        )
        and isinstance(output_component_ids, list)
        and output_component_ids
        and all(
            isinstance(component_id, str) and component_id
            for component_id in output_component_ids
        )
        and step.get("uses") == []
        and step.get("bindings") == []
        and isinstance(side_conditions, list)
        and all(isinstance(condition, str) and condition for condition in side_conditions)
        and (
            side_conditions == []
            or (
                legacy_string_side_conditions_reviewed
                and side_conditions == sorted(set(side_conditions))
            )
        )
        and step.get("semantic_transports") == []
        and re.search(
            r"\b(?:basis|component|entity|foundation|step):[A-Za-z_]",
            recipe_text,
        )
        is None
    )


def _manifest_lifecycle_violations(raw: dict[str, Any]) -> list[str]:
    kind = raw.get("gate_kind")
    proof_contract = raw.get("proof_contract")
    if not isinstance(proof_contract, dict):
        return ["proof_contract must be an object"]
    complete = proof_contract.get("decomposition_complete")
    recipe = proof_contract.get("recipe")
    if kind == "expansion":
        violations: list[str] = []
        if complete is not False:
            violations.append("expansion has decomposition_complete=true")
        if recipe not in (None, []):
            violations.append("expansion contains a proof recipe")
        return violations
    if kind in {"atomic", "composite", "existing-producer"} and complete is not True:
        return [f"{kind} is not marked decomposition_complete"]
    return []


def _exact_target_signature_artifact(
    unit_dir: Path,
    gate_declaration: str,
) -> dict[str, str] | None:
    workcard = unit_dir / "WORKCARD.md"
    if not workcard.is_file():
        return None
    text = workcard.read_text(encoding="utf-8", errors="replace")
    short_name = gate_declaration.rsplit(".", 1)[-1]
    lean_blocks = re.findall(r"```lean\s*(.*?)```", text, flags=re.DOTALL)
    if not any(re.search(rf"\b{re.escape(short_name)}\b", block) for block in lean_blocks):
        return None
    return {
        "path": workcard.as_posix(),
        "sha256": sha256_file(workcard),
        "gate_declaration": gate_declaration,
    }


def _normalized_exact_target_signature_artifact(
    unit_dir: Path,
    gate_declaration: str,
) -> dict[str, str] | None:
    """Return a name-independent fingerprint of the exact fenced Gate target.

    The ordinary exact-target artifact intentionally pins the complete
    WORKCARD because claim admission must notice any contract edit.  Reuse
    discovery needs a different identity: two branches may give the same Gate
    proposition different declaration names or surround it with different
    prose.  Compare only the fenced Lean block that declares the Gate, replace
    that declaration's short name by one canonical token, and normalize
    whitespace.  This is deliberately exact rather than heuristic; equivalent
    but non-identical propositions still require an explicit transport Gate.
    """

    workcard = unit_dir / "WORKCARD.md"
    if not workcard.is_file():
        return None
    text = workcard.read_text(encoding="utf-8", errors="replace")
    short_name = gate_declaration.rsplit(".", 1)[-1]
    lean_blocks = re.findall(r"```lean\s*(.*?)```", text, flags=re.DOTALL)
    block = next(
        (
            candidate
            for candidate in lean_blocks
            if re.search(rf"\b{re.escape(short_name)}\b", candidate)
        ),
        None,
    )
    if block is None:
        return None
    normalized = re.sub(
        rf"\b{re.escape(short_name)}\b",
        "__PROOF_ENGINE_GATE__",
        block,
    )
    normalized = " ".join(normalized.split())
    if not normalized:
        return None
    return {
        "path": workcard.as_posix(),
        "workcard_sha256": sha256_file(workcard),
        "gate_declaration": gate_declaration,
        "normalized_signature": normalized,
        "normalized_signature_sha256": sha256_bytes(normalized.encode("utf-8")),
    }
SEMANTIC_PROFILE_FIELDS = ("object", "scope", "normalization")
SEMANTIC_COMPONENT_DECLARATION_KINDS = {
    "abbrev",
    "class",
    "def",
    "inductive",
    "structure",
}
GATE_OUTPUT_DECLARATION_KINDS = SEMANTIC_COMPONENT_DECLARATION_KINDS | {
    "lemma",
    "theorem",
}
DECLARATION_NAME_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_'.]*")
DECLARATION_SIGNATURE_TOKEN_RE = re.compile(
    r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"
)
FOUNDATION_DECLARATION_NAME_RE = re.compile(
    r"[A-Za-z_][A-Za-z0-9_'.\u2070-\u209f]*"
)


def _declaration_signature_text(declaration: Any) -> str:
    """Return the declaration header, excluding its proof or value body."""

    text = declaration.text
    depths = {"(": 0, "[": 0, "{": 0}
    closing = {")": "(", "]": "[", "}": "{"}
    for index, char in enumerate(text):
        if char in depths:
            depths[char] += 1
        elif char in closing:
            opener = closing[char]
            depths[opener] = max(0, depths[opener] - 1)
        elif (
            char == ":"
            and index + 1 < len(text)
            and text[index + 1] == "="
            and not any(depths.values())
        ):
            return text[:index]
    where_match = re.search(r"(?m)^\s*where\s*$", text)
    if where_match is not None:
        return text[: where_match.start()]
    return text


def _declaration_result_text(declaration: Any) -> str:
    """Return the top-level result type of one parsed declaration header."""

    signature = _declaration_signature_text(declaration)
    depths = {"(": 0, "[": 0, "{": 0}
    closing = {")": "(", "]": "[", "}": "{"}
    for index, char in enumerate(signature):
        if char in depths:
            depths[char] += 1
        elif char in closing:
            opener = closing[char]
            depths[opener] = max(0, depths[opener] - 1)
        elif char == ":" and not any(depths.values()):
            return signature[index + 1 :]
    return ""


def _declaration_value_text(declaration: Any) -> str:
    """Return the top-level value body following ``:=`` for one declaration."""

    text = declaration.text
    depths = {"(": 0, "[": 0, "{": 0}
    closing = {")": "(", "]": "[", "}": "{"}
    for index, char in enumerate(text):
        if char in depths:
            depths[char] += 1
        elif char in closing:
            opener = closing[char]
            depths[opener] = max(0, depths[opener] - 1)
        elif (
            char == ":"
            and index + 1 < len(text)
            and text[index + 1] == "="
            and not any(depths.values())
        ):
            return text[index + 2 :]
    return ""


def _close_literally_states_gate_body(gate: Any, close: Any) -> bool:
    """Accept a close whose result repeats a Prop gate body literally.

    This is deliberately syntactic.  It supports a cache boundary where Lean
    cannot afford to reduce a large named Gate in the close theorem header,
    without accepting an equivalent-looking wrapper or asking the scanner to
    reconstruct definitional equality.  Apart from whitespace, the close
    result must be the exact value body of a same-module ``def``/``abbrev``
    whose declared result is literally ``Prop``.
    """

    if gate is None or close is None:
        return False
    if gate.module != close.module or gate.kind not in {"def", "abbrev"}:
        return False
    if close.kind not in {"lemma", "theorem"}:
        return False
    if " ".join(_declaration_result_text(gate).split()) != "Prop":
        return False
    # The source parser assigns declaration modifiers immediately preceding the
    # next declaration to the current block.  They are not part of this Gate's
    # value.  Trim only an unindented modifier line; an option inside the Gate
    # body remains fail-closed rather than being normalized away.
    gate_value = re.split(
        r"(?m)^set_option\s+", _declaration_value_text(gate), maxsplit=1
    )[0]
    gate_body = " ".join(gate_value.split())
    close_result = " ".join(_declaration_result_text(close).split())
    return bool(gate_body) and gate_body == close_result


def _signature_mentions(
    declaration: Any,
    semantic_declaration: Any,
    *,
    direct: dict[str, set[str]] | None = None,
) -> bool:
    if declaration.name == semantic_declaration.name:
        return True
    tokens = set(
        DECLARATION_SIGNATURE_TOKEN_RE.findall(
            _declaration_signature_text(declaration)
        )
    )
    if (
        semantic_declaration.name in tokens
        or semantic_declaration.short_name in tokens
    ):
        return True
    # A namespace/section ``variable`` binder is part of the elaborated theorem
    # telescope only when its local name occurs in that declaration's written
    # signature.  The source parser records the corresponding type tokens
    # separately so they cannot be confused with proof-body uses.  Accept one
    # only when ordinary namespace/open resolution found the exact full
    # declaration; ambiguous same-named types therefore remain fail-closed.
    ambient_tokens = set(
        getattr(declaration, "ambient_signature_tokens", ())
    )
    if (
        semantic_declaration.name in ambient_tokens
        or semantic_declaration.short_name in ambient_tokens
    ):
        return bool(
            direct is not None
            and semantic_declaration.name
            in direct.get(declaration.name, set())
        )
    # Namespace-scoped variables are often used through receiver notation in a
    # theorem header (for example ``data.leftSourcePrimes``).  The source
    # parser intentionally does not synthesize the surrounding variable
    # telescope, so the exact projection appears only as ``receiver.short``.
    # Accept that spelling only when producer and semantic definition share
    # the same Lean namespace; this keeps unrelated same-named projections
    # fail-closed.
    producer_namespace = declaration.name.rsplit(".", 1)[0]
    semantic_namespace = semantic_declaration.name.rsplit(".", 1)[0]
    suffix = f".{semantic_declaration.short_name}"
    if producer_namespace == semantic_namespace:
        return any(token.endswith(suffix) for token in tokens)
    # A theorem in a downstream namespace can use a projection from an imported
    # structure through receiver notation (`data.period`).  Accept that exact
    # cross-namespace spelling only when the structure type itself is present
    # in the same signature.  This remains fail-closed against unrelated
    # projections sharing a common short field name.
    semantic_parent = semantic_declaration.name.rsplit(".", 2)[-2]
    parent_in_signature = any(
        token == semantic_parent or token.endswith(f".{semantic_parent}")
        for token in tokens
    )
    return parent_in_signature and any(token.endswith(suffix) for token in tokens)


def _signature_transparently_mentions(
    declaration: Any,
    semantic_declaration: Any,
    *,
    direct: dict[str, set[str]],
    declarations_by_name: dict[str, Any],
) -> bool:
    """Accept a component exposed through transparent result definitions.

    Existing-producer leaves may pin a theorem whose result is stated through
    a project ``def`` and whose paper-level factors occur in that definition's
    body.  Lean sees those factors by definitional reduction, so rejecting the
    leaf merely because the theorem header names the outer definition would
    force a wrapper theorem.  Start only from definitions literally present in
    the producer signature, then follow project-local ``def``/``abbrev`` bodies;
    theorem proof dependencies are deliberately never traversed.
    """

    if _signature_mentions(
        declaration, semantic_declaration, direct=direct
    ):
        return True

    frontier: list[str] = []
    for dependency_name in direct.get(declaration.name, set()):
        dependency = declarations_by_name.get(dependency_name)
        if (
            dependency is not None
            and dependency.kind in {"def", "abbrev"}
            and _signature_mentions(declaration, dependency, direct=direct)
        ):
            frontier.append(dependency_name)

    visited: set[str] = set()
    while frontier:
        current_name = frontier.pop()
        if current_name in visited:
            continue
        visited.add(current_name)
        if current_name == semantic_declaration.name:
            return True
        for dependency_name in direct.get(current_name, set()):
            if dependency_name == semantic_declaration.name:
                return True
            dependency = declarations_by_name.get(dependency_name)
            if (
                dependency is not None
                and dependency.kind in {"def", "abbrev"}
                and dependency_name not in visited
            ):
                frontier.append(dependency_name)
    return False


def _is_explicit_proof_only_prop_structure_basis(
    declaration: Any,
    *,
    gate_declaration_name: str,
    entry_module: str,
    component_ids: list[str],
    check_id: Any,
    direct: dict[str, set[str]],
    declarations_by_name: dict[str, Any],
) -> bool:
    """Allow an external Prop structure only when it is an explicit premise.

    Names ending in ``Gate`` are conservatively classified as gates. Some
    source interfaces are instead Prop-valued structures whose fields are
    evidence carried by an explicit binder of the current Gate. Requiring a
    child entity for such an arbitrary premise would turn a parameter into a
    theorem. Keep the exception narrow: source-local structures/classes only,
    no component or check claim, and a parser-confirmed explicit binder in the
    current Gate signature. A proposition used as the Gate result does not
    match the binder pattern and remains rejected.
    """

    if declaration.kind not in {"structure", "class"}:
        return False
    if declaration.module == entry_module or component_ids or check_id is not None:
        return False
    if re.search(r":\s*Prop\s+where\b", declaration.text) is None:
        return False
    gate = declarations_by_name.get(gate_declaration_name)
    if gate is None or (
        not _signature_mentions(gate, declaration, direct=direct)
        and declaration.name not in direct.get(gate.name, set())
    ):
        return False
    type_names = "|".join(
        sorted(
            {re.escape(declaration.name), re.escape(declaration.short_name)},
            key=len,
            reverse=True,
        )
    )
    explicit_binder = re.compile(
        rf"(?:\(\s*|\{{\s*|\[\s*|∀\s+)[^:()\[\]{{}}]*"
        rf"\b[A-Za-z_][A-Za-z0-9_']*\s*:\s*(?:{type_names})\b"
    )
    explicit_arrow_premise = re.compile(
        rf"(?:{type_names})\b[\s\S]{{0,300}}?(?:->|→)"
    )
    return bool(
        explicit_binder.search(gate.text)
        or explicit_arrow_premise.search(gate.text)
    )


def _prop_structure_result_child_gates(
    basis_declaration: Any,
    dependency: Any,
    *,
    component_ids: list[str],
    check_id: Any,
    child_gate_contracts: list[tuple[str, str]],
    direct: dict[str, set[str]],
    declarations_by_name: dict[str, Any],
) -> list[str]:
    """Find planned children consuming an exact basis method's Prop result."""

    if component_ids or check_id is not None:
        return []
    if dependency.kind not in {"structure", "class"}:
        return []
    if re.search(r":\s*Prop\s+where\b", dependency.text) is None:
        return []
    result_tokens = set(DECLARATION_NAME_RE.findall(_declaration_result_text(basis_declaration)))
    if dependency.name not in result_tokens and dependency.short_name not in result_tokens:
        return []
    return sorted(
        gate_name
        for gate_name, entry_module in child_gate_contracts
        if _is_explicit_proof_only_prop_structure_basis(
            dependency,
            gate_declaration_name=gate_name,
            entry_module=entry_module,
            component_ids=[],
            check_id=None,
            direct=direct,
            declarations_by_name=declarations_by_name,
        )
    )


def _public_signature_dependencies(
    declaration: Any,
    *,
    direct: dict[str, set[str]],
    declarations_by_name: dict[str, Any],
) -> list[str]:
    """Expand transparent private aliases without exporting their private name.

    A public theorem/definition may spell a parameter type through a module-
    local ``private abbrev``.  That alias is not a name an external Gate can
    lawfully bind as a recipe foundation.  Follow only parser-confirmed private
    abbrevs to their project-local semantic dependencies and keep those public
    dependencies in the external contract.  Private theorems/definitions and
    an alias with no resolvable project dependency remain visible to the caller
    and therefore fail closed in ordinary foundation validation.
    """

    def contract_candidate(name: str) -> bool:
        candidate = declarations_by_name[name]
        return bool(
            candidate.kind in SEMANTIC_COMPONENT_DECLARATION_KINDS
            or candidate.is_gate
            # A private proposition used in a public signature must not be
            # made externally bindable or silently erased. Preserve it so the
            # caller's private-declaration guard rejects the hidden premise.
            or (
                candidate.kind in {"lemma", "theorem"}
                and re.match(r"\s*private\b", candidate.text)
            )
        )

    initial = {
        dependency_name
        for dependency_name in direct.get(declaration.name, set())
        if dependency_name in declarations_by_name
        and _signature_mentions(
            declaration,
            declarations_by_name[dependency_name],
            direct=direct,
        )
        and contract_candidate(dependency_name)
    }
    result: set[str] = set()
    expanded: set[str] = set()
    visiting: set[str] = set()

    def expand_dependency(dependency_name: str) -> None:
        dependency = declarations_by_name[dependency_name]
        is_private = re.match(r"\s*private\b", dependency.text) is not None
        if not (is_private and dependency.kind == "abbrev"):
            result.add(dependency_name)
            return
        if dependency_name in expanded:
            # Several public signatures can converge through the same private
            # alias.  Revisiting an alias that was already fully expanded is a
            # DAG join, not a dependency cycle.
            return
        if dependency_name in visiting:
            raise ValidationError(
                "private abbrev dependency cycle while normalizing signature "
                f"foundations: {dependency_name}"
            )
        visiting.add(dependency_name)
        replacements = {
            candidate
            for candidate in direct.get(dependency_name, set())
            if candidate in declarations_by_name
            # The lightweight dependency scanner can retain the declaration's
            # own short alias token from the left-hand side of a private
            # ``abbrev``.  Lean does not admit a genuinely recursive abbrev,
            # so this self-edge is parser noise, not a semantic dependency.
            # Ignore only the exact self-edge; mutual/private alias cycles
            # remain in the queue and still fail closed below.
            and candidate != dependency_name
            and contract_candidate(candidate)
        }
        if not replacements:
            # Preserve the private name so the caller reports it as a hidden,
            # non-consumable dependency instead of silently dropping an alias
            # whose RHS the source scanner could not resolve.
            result.add(dependency_name)
        else:
            for candidate in sorted(replacements):
                expand_dependency(candidate)
        visiting.remove(dependency_name)
        expanded.add(dependency_name)

    for dependency_name in sorted(initial):
        expand_dependency(dependency_name)
    return sorted(result)


def _has_reusable_semantic_declaration(component: dict[str, Any]) -> bool:
    """Recognize only materialized Lean declarations as reusable dependencies."""

    if component.get("evidence_kind") == "lean-definition":
        return True
    return bool(
        component.get("evidence_kind") in GATE_OUTPUT_EVIDENCE_KINDS
        and component.get("materialized") is True
        and isinstance(component.get("declaration"), str)
        and component["declaration"]
        and component.get("materialization_kind")
        in {"semantic-definition", "close-theorem"}
    )


def _is_exact_producer_gate_dependency(
    component: dict[str, Any],
    dependency_name: str,
    *,
    dependency_is_gate: bool,
) -> bool:
    """Recognize only the exact Gate proved by one materialized close theorem."""

    planned_declaration = component.get("planned_declaration")
    if not (
        dependency_is_gate
        and component.get("evidence_kind") in GATE_OUTPUT_EVIDENCE_KINDS
        and isinstance(planned_declaration, str)
        and planned_declaration.endswith("_kernelOnly")
    ):
        return False
    close_stem = planned_declaration[: -len("_kernelOnly")]
    return dependency_name in {close_stem + "Gate", close_stem + "_Gate"}


def _producer_local_semantic_contracts(
    paths: Any, config: Any
) -> dict[str, dict[str, Any]]:
    """Index exact local helper boundaries declared by each live producer.

    A close theorem may transparently consume a helper definition emitted in
    the same Entry file.  Such a helper is not a reusable project component,
    but it is an explicit part of the producer contract when it appears in
    ``lean_contract.semantic_declarations``.  Keep this index deliberately
    narrow: malformed or duplicate producer manifests provide no boundary and
    are still rejected by normal entity validation.
    """

    contracts: dict[str, dict[str, Any]] = {}
    ambiguous: set[str] = set()
    if not config.gate_units_root.is_dir():
        return contracts
    manifest_rows: list[tuple[Path, dict[str, Any]]] = []
    for manifest_path in sorted(config.gate_units_root.rglob(config.gate_manifest_name)):
        try:
            raw = load_json(manifest_path)
        except (ValidationError, OSError, json.JSONDecodeError):
            continue
        if not isinstance(raw, dict):
            continue
        manifest_rows.append((manifest_path, raw))
    gate_declarations_by_entity: dict[str, set[str]] = defaultdict(set)
    for _, raw in manifest_rows:
        entity_id = raw.get("entity_id")
        lean_contract = raw.get("lean_contract")
        if not isinstance(entity_id, str) or not isinstance(lean_contract, dict):
            continue
        gate_declaration = lean_contract.get("gate_declaration")
        if isinstance(gate_declaration, str) and gate_declaration:
            gate_declarations_by_entity[entity_id].add(gate_declaration)
    unique_gate_declaration_by_entity = {
        entity_id: next(iter(declarations))
        for entity_id, declarations in gate_declarations_by_entity.items()
        if len(declarations) == 1
    }
    for manifest_path, raw in manifest_rows:
        entity_id = raw.get("entity_id")
        lean_contract = raw.get("lean_contract")
        if not isinstance(entity_id, str) or not entity_id or not isinstance(
            lean_contract, dict
        ):
            continue
        close_declaration = lean_contract.get("close_declaration")
        gate_declaration = lean_contract.get("gate_declaration")
        entry_module = lean_contract.get("entry_module")
        semantic_declarations = lean_contract.get("semantic_declarations", [])
        if (
            not isinstance(close_declaration, str)
            or not close_declaration
            or not isinstance(gate_declaration, str)
            or not gate_declaration
            or not isinstance(entry_module, str)
            or not entry_module
            or not isinstance(semantic_declarations, list)
            or semantic_declarations != sorted(set(semantic_declarations))
            or not all(
                isinstance(item, str) and item for item in semantic_declarations
            )
        ):
            continue
        if entity_id in contracts:
            ambiguous.add(entity_id)
            contracts.pop(entity_id, None)
            continue
        if entity_id in ambiguous:
            continue
        proof_only_prop_basis: dict[str, str] = {}
        assembly_basis = raw.get("assembly_basis", [])
        if isinstance(assembly_basis, list):
            for basis_row in assembly_basis:
                if not isinstance(basis_row, dict):
                    continue
                declaration_name = basis_row.get("declaration")
                declaration_sha256 = basis_row.get("declaration_sha256")
                component_ids = basis_row.get("component_ids")
                if (
                    isinstance(declaration_name, str)
                    and declaration_name
                    and isinstance(declaration_sha256, str)
                    and re.fullmatch(r"[0-9a-fA-F]{64}", declaration_sha256)
                    and component_ids == []
                    and basis_row.get("check_id") is None
                ):
                    proof_only_prop_basis[declaration_name] = declaration_sha256.lower()
        contracts[entity_id] = {
            "close_declaration": close_declaration,
            "gate_declaration": gate_declaration,
            "entry_module": entry_module,
            "semantic_declarations": frozenset(semantic_declarations),
            "proof_only_prop_basis": proof_only_prop_basis,
            "dependency_gate_declarations": frozenset(
                unique_gate_declaration_by_entity[dependency_id]
                for dependency in raw.get("dependencies", [])
                if isinstance(dependency, dict)
                and isinstance(dependency.get("entity_id"), str)
                and (dependency_id := dependency["entity_id"])
                in unique_gate_declaration_by_entity
            ),
            "unit_prefix": project_relative(
                paths.root, manifest_path.parent
            ).replace("\\", "/")
            + "/",
        }
    return contracts


def _is_declared_producer_child_gate_dependency(
    component: dict[str, Any],
    dependency_name: str,
    *,
    dependency_is_gate: bool,
    producer_contracts: dict[str, dict[str, Any]],
) -> bool:
    """Seal only child Gate types explicitly named by the producer DAG.

    A composite close theorem necessarily mentions the Gate propositions of
    the child close theorems used in its proof.  Those are not hidden semantic
    inputs when the producer manifest already declares the exact child entity
    dependency.  Keep the exception narrow to materialized close-theorem
    outputs and exact registered child Gate declarations.
    """

    if not dependency_is_gate or component.get("materialization_kind") != (
        "close-theorem"
    ):
        return False
    producer_entity_id = component.get("producer_entity_id")
    if not isinstance(producer_entity_id, str):
        return False
    contract = producer_contracts.get(producer_entity_id)
    return bool(
        isinstance(contract, dict)
        and component.get("planned_declaration") == contract["close_declaration"]
        and dependency_name in contract["dependency_gate_declarations"]
    )


def _is_parser_generated_structure_projection(
    consumer_name: str,
    parent_name: str,
    *,
    direct: dict[str, set[str]],
    declarations_by_name: dict[str, Any],
) -> bool:
    """A generated field is part of its parent type, not independent reuse."""
    consumer = declarations_by_name.get(consumer_name)
    parent = declarations_by_name.get(parent_name)
    return bool(
        consumer is not None
        and parent is not None
        and consumer.kind == "def"
        and parent.kind in {"structure", "class"}
        and consumer.name.startswith(parent_name + ".")
        and consumer.module == parent.module
        and consumer.path == parent.path
        and consumer.text == parent.text
        and getattr(consumer, "identifier_tokens", ()) == (parent_name,)
        and direct.get(consumer_name, set()) == {parent_name}
    )


def _is_declared_producer_local_semantic_dependency(
    component: dict[str, Any],
    dependency_name: str,
    dependency: Any,
    producer_contracts: dict[str, dict[str, Any]],
    *,
    direct: dict[str, set[str]],
    declarations_by_name: dict[str, Any],
) -> bool:
    """Accept only a declared helper in its own close theorem and gate folder.

    Parser-generated projections of an explicitly declared local structure are
    the same internal interface boundary.  Require the parser's exact
    structure-projection shape (one structure/class parent, identical source
    block and path) so ordinary helper definitions remain fail-closed.
    """

    if (
        component.get("evidence_kind") not in GATE_OUTPUT_EVIDENCE_KINDS
        or component.get("materialization_kind") != "close-theorem"
    ):
        return False
    producer_entity_id = component.get("producer_entity_id")
    if not isinstance(producer_entity_id, str):
        return False
    contract = producer_contracts.get(producer_entity_id)
    if not isinstance(contract, dict):
        return False
    if component.get("planned_declaration") != contract["close_declaration"]:
        return False
    semantic_declarations = contract["semantic_declarations"]
    declared_dependency = dependency_name in semantic_declarations
    if declared_dependency:
        if dependency.is_gate or dependency.kind not in (
            SEMANTIC_COMPONENT_DECLARATION_KINDS | {"structure", "class"}
        ):
            return False
    else:
        if dependency.kind != "def":
            return False
        parents = set(direct.get(dependency_name, set()))
        if len(parents) != 1:
            return False
        parent_name = next(iter(parents))
        if parent_name not in semantic_declarations:
            return False
        parent = declarations_by_name.get(parent_name)
        if not (
            parent is not None
            and parent.kind in {"structure", "class"}
            and dependency.path == parent.path
            and dependency.text == parent.text
        ):
            return False
    prefix = contract["unit_prefix"]
    component_source = component.get("source")
    return bool(
        isinstance(component_source, dict)
        and isinstance(component_source.get("path"), str)
        and component_source["path"].replace("\\", "/").startswith(prefix)
        and dependency.path.replace("\\", "/").startswith(prefix)
    )


def _is_declared_producer_prop_premise_basis_dependency(
    component: dict[str, Any],
    dependency_name: str,
    dependency: Any,
    producer_contracts: dict[str, dict[str, Any]],
    *,
    direct: dict[str, set[str]],
    declarations_by_name: dict[str, Any],
) -> bool:
    """Honor an exact proof-only Prop premise in its producer output cone."""

    if (
        component.get("evidence_kind") not in GATE_OUTPUT_EVIDENCE_KINDS
        or component.get("materialization_kind") != "close-theorem"
    ):
        return False
    producer_entity_id = component.get("producer_entity_id")
    if not isinstance(producer_entity_id, str):
        return False
    contract = producer_contracts.get(producer_entity_id)
    if not isinstance(contract, dict):
        return False
    if component.get("planned_declaration") != contract["close_declaration"]:
        return False
    expected_sha256 = contract["proof_only_prop_basis"].get(dependency_name)
    if expected_sha256 is None or expected_sha256 != sha256_bytes(
        dependency.text.encode("utf-8")
    ):
        return False
    prefix = contract["unit_prefix"]
    component_source = component.get("source")
    if not (
        isinstance(component_source, dict)
        and isinstance(component_source.get("path"), str)
        and component_source["path"].replace("\\", "/").startswith(prefix)
    ):
        return False
    return _is_explicit_proof_only_prop_structure_basis(
        dependency,
        gate_declaration_name=contract["gate_declaration"],
        entry_module=contract["entry_module"],
        component_ids=[],
        check_id=None,
        direct=direct,
        declarations_by_name=declarations_by_name,
    )


def _load_semantic_components_once(
    paths: Any,
    config: Any,
    declarations: list[Any],
    references: dict[str, dict[str, Any]],
    direct: dict[str, set[str]],
    reachable_modules: set[str],
    component_scope_ids: set[str] | None = None,
    component_rows: list[Any] | None = None,
) -> dict[str, dict[str, Any]]:
    if not config.semantic_components_path.is_file():
        raise ValidationError(
            "Lean semantic component registry is missing; run the current Lean graph initializer"
        )
    payload = load_json(config.semantic_components_path)
    if not isinstance(payload, dict) or payload.get("schema_version") != 1:
        raise ValidationError("lean-semantic-components.json schema_version must be 1")
    rows = component_rows if component_rows is not None else payload.get("components")
    if not isinstance(rows, list):
        raise ValidationError("lean-semantic-components.json.components must be an array")
    by_name = {item.name: item for item in declarations}
    consumers: dict[str, set[str]] = {item.name: set() for item in declarations}
    for consumer_name, dependency_names in direct.items():
        for dependency_name in dependency_names:
            consumers.setdefault(dependency_name, set()).add(consumer_name)
    producer_local_semantic_contracts = _producer_local_semantic_contracts(
        paths, config
    )
    result: dict[str, dict[str, Any]] = {}
    declaration_owners: dict[str, str] = {}
    reference_owners: dict[tuple[str, str], str] = {}
    for number, row in enumerate(rows):
        if component_scope_ids is not None:
            # A focused claim owns only its frozen component closure.  A
            # concurrently drafted sibling row may be temporarily incomplete;
            # it is ambient state and must not invalidate this worker's proof.
            if not isinstance(row, dict) or row.get("id") not in component_scope_ids:
                continue
        if not isinstance(row, dict):
            raise ValidationError(f"semantic component {number} must be an object")
        component_id = _text(row.get("id"), f"semantic component {number}.id")
        if not re.fullmatch(r"SEM-[A-Z0-9][A-Z0-9-]*", component_id):
            raise ValidationError(
                f"semantic component id must use canonical SEM-... form: {component_id}"
            )
        if component_id in result:
            raise ValidationError(f"duplicate semantic component id: {component_id}")
        evidence_kind = _text(
            row.get("evidence_kind"), f"semantic component {component_id}.evidence_kind"
        )
        if evidence_kind not in {
            "lean-definition",
            "reference-definition",
            "gate-output-definition",
            "gate-output-theorem",
        }:
            raise ValidationError(
                f"semantic component {component_id}.evidence_kind must be lean-definition "
                "reference-definition, gate-output-definition, or gate-output-theorem"
            )
        roles = row.get("roles")
        if (
            not isinstance(roles, list)
            or not roles
            or roles != sorted(set(roles))
            or not all(isinstance(item, str) and item in SEMANTIC_COMPONENT_ROLES for item in roles)
        ):
            raise ValidationError(
                f"semantic component {component_id}.roles must be sorted unique known roles"
            )
        definition = _text(row.get("definition"), f"semantic component {component_id}.definition")
        if len(definition) < 24:
            raise ValidationError(
                f"semantic component {component_id}.definition must state the mathematical object"
            )
        common = {
            "id": component_id,
            "evidence_kind": evidence_kind,
            "definition": definition,
            "roles": roles,
        }
        if evidence_kind == "lean-definition":
            declaration_name = _text(
                row.get("declaration"), f"semantic component {component_id}.declaration"
            )
            declaration = by_name.get(declaration_name)
            if declaration is None:
                raise ValidationError(
                    f"semantic component {component_id} declaration does not exist: {declaration_name}"
                )
            if declaration.kind not in SEMANTIC_COMPONENT_DECLARATION_KINDS:
                raise ValidationError(
                    f"semantic component {component_id} must bind a mathematical definition, "
                    f"not {declaration.kind} {declaration_name}"
                )
            if declaration.is_gate and "target" not in roles:
                raise ValidationError(
                    f"semantic component {component_id} cannot bind unresolved gate declaration "
                    f"{declaration_name}; bind its underlying mathematical object instead"
                )
            owner = declaration_owners.get(declaration_name)
            if owner is not None:
                raise ValidationError(
                    f"semantic declaration {declaration_name} has two component ids: "
                    f"{owner}, {component_id}; reuse one component entity"
                )
            expected = _text(
                row.get("declaration_sha256"),
                f"semantic component {component_id}.declaration_sha256",
            ).lower()
            actual = sha256_bytes(declaration.text.encode("utf-8"))
            if expected != actual:
                raise ValidationError(
                    f"semantic component declaration drifted: {component_id} ({declaration_name})"
                )
            declaration_owners[declaration_name] = component_id
            result[component_id] = {
                **common,
                "declaration": declaration_name,
                "declaration_sha256": actual,
                "reference_id": None,
                "source": {
                    "path": declaration.path.replace("\\", "/"),
                    "line": declaration.line,
                    "kind": declaration.kind,
                },
            }
        elif evidence_kind == "reference-definition":
            if row.get("declaration") is not None or row.get("declaration_sha256") is not None:
                raise ValidationError(
                    f"reference semantic component {component_id} cannot claim a Lean declaration"
                )
            reference_id = _text(
                row.get("reference_id"), f"semantic component {component_id}.reference_id"
            )
            if reference_id not in references:
                raise ValidationError(
                    f"semantic component {component_id} names unknown reference {reference_id}"
                )
            _verify_reference(paths.root, reference_id, references[reference_id])
            key = (reference_id, definition)
            owner = reference_owners.get(key)
            if owner is not None:
                raise ValidationError(
                    f"reference definition already has semantic component {owner}; reuse it"
                )
            reference_owners[key] = component_id
            result[component_id] = {
                **common,
                "declaration": None,
                "declaration_sha256": None,
                "reference_id": reference_id,
                "source": None,
            }
        else:
            if row.get("declaration_sha256") is not None:
                raise ValidationError(
                    f"planned gate output {component_id} cannot preclaim a declaration hash"
                )
            producer_entity_id = _text(
                row.get("producer_entity_id"),
                f"semantic component {component_id}.producer_entity_id",
            )
            planned_declaration = _text(
                row.get("planned_declaration"),
                f"semantic component {component_id}.planned_declaration",
            )
            reference_id = _text(
                row.get("reference_id"), f"semantic component {component_id}.reference_id"
            )
            if reference_id not in references:
                raise ValidationError(
                    f"semantic component {component_id} names unknown reference {reference_id}"
                )
            _verify_reference(paths.root, reference_id, references[reference_id])
            declaration = by_name.get(planned_declaration)
            if declaration is not None and declaration.kind not in GATE_OUTPUT_DECLARATION_KINDS:
                raise ValidationError(
                    f"planned gate output {component_id} materialized as {declaration.kind}, "
                    "not a semantic definition or close theorem"
                )
            if declaration is not None and declaration.is_gate:
                raise ValidationError(
                    f"planned gate output {component_id} cannot materialize as unresolved Gate "
                    f"{planned_declaration}; bind a new semantic definition or the producer's "
                    "exact close theorem"
                )
            materialization_kind = None
            if declaration is not None:
                materialization_kind = (
                    "close-theorem"
                    if declaration.kind in {"lemma", "theorem"}
                    else "semantic-definition"
                )
            result[component_id] = {
                **common,
                "declaration": planned_declaration if declaration is not None else None,
                "planned_declaration": planned_declaration,
                "declaration_sha256": (
                    sha256_bytes(declaration.text.encode("utf-8"))
                    if declaration is not None
                    else None
                ),
                "producer_entity_id": producer_entity_id,
                "reference_id": reference_id,
                "materialized": declaration is not None,
                "materialization_kind": materialization_kind,
                "source": (
                    {
                        "path": declaration.path.replace("\\", "/"),
                        "line": declaration.line,
                        "kind": declaration.kind,
                    }
                    if declaration is not None
                    else None
                ),
            }

    declaration_components = {
        item["declaration"]: component_id
        for component_id, item in result.items()
        if _has_reusable_semantic_declaration(item)
    }
    for component_id, item in result.items():
        if not _has_reusable_semantic_declaration(item):
            item["dependency_component_ids"] = []
            item["foundation_declarations"] = []
            continue
        declaration = by_name[item["declaration"]]
        semantic_dependencies = sorted(
            dependency_name
            for dependency_name in direct.get(declaration.name, set())
            if dependency_name in by_name
            and (
                by_name[dependency_name].kind in SEMANTIC_COMPONENT_DECLARATION_KINDS
                or by_name[dependency_name].is_gate
            )
        )
        dependency_component_ids: list[str] = []
        foundation_declarations: list[str] = []
        unresolved: list[str] = []
        for dependency_name in semantic_dependencies:
            dependency_component_id = declaration_components.get(dependency_name)
            if dependency_component_id is not None:
                dependency_component_ids.append(dependency_component_id)
                continue
            dependency = by_name[dependency_name]
            if _is_exact_producer_gate_dependency(
                item,
                dependency_name,
                dependency_is_gate=dependency.is_gate,
            ):
                # A gate-output component materialized by the producer's close
                # theorem necessarily has that same producer Gate as its
                # proposition type.  This is an internal proof boundary, not
                # an unregistered external semantic dependency.  The exact
                # naming relation keeps unrelated Gate dependencies
                # fail-closed.
                continue
            if _is_declared_producer_child_gate_dependency(
                item,
                dependency_name,
                dependency_is_gate=dependency.is_gate,
                producer_contracts=producer_local_semantic_contracts,
            ):
                continue
            if _is_declared_producer_local_semantic_dependency(
                item,
                dependency_name,
                dependency,
                producer_local_semantic_contracts,
                direct=direct,
                declarations_by_name=by_name,
            ):
                # The helper is explicitly frozen as a semantic declaration
                # of this exact producer, and both declarations live in the
                # same gate folder.  It is an implementation boundary of the
                # close theorem, not a reusable external mathematical input.
                continue
            if _is_declared_producer_prop_premise_basis_dependency(
                item,
                dependency_name,
                dependency,
                producer_local_semantic_contracts,
                direct=direct,
                declarations_by_name=by_name,
            ):
                # The close theorem transparently carries an external
                # Prop-valued structure that is an explicit premise of this
                # exact Gate.  Its hash-pinned, component-free basis row is a
                # proof boundary; it is not a reusable mathematical output.
                continue
            reusable_consumers = consumers.get(dependency_name, set()) - {declaration.name}
            if (
                not dependency.is_gate
                and dependency.module in reachable_modules
                and reusable_consumers
                and not dependency.path.replace("\\", "/").startswith(
                    project_relative(paths.root, config.gate_units_root).replace("\\", "/") + "/"
                )
            ):
                foundation_declarations.append(dependency_name)
                continue
            unresolved.append(dependency_name)
        if unresolved:
            raise ValidationError(
                f"semantic component {component_id} hides unregistered, non-reusable "
                "semantic dependencies; register each as a component or first establish it "
                "as a root-reachable declaration with an independent consumer: "
                + ", ".join(unresolved)
            )
        item["dependency_component_ids"] = sorted(set(dependency_component_ids))
        item["foundation_declarations"] = sorted(set(foundation_declarations))

    colours = {component_id: 0 for component_id in result}

    def visit_component(component_id: str) -> None:
        colours[component_id] = 1
        for dependency_component_id in result[component_id]["dependency_component_ids"]:
            if colours[dependency_component_id] == 1:
                raise ValidationError(
                    f"semantic component dependency cycle through {dependency_component_id}"
                )
            if colours[dependency_component_id] == 0:
                visit_component(dependency_component_id)
        colours[component_id] = 2

    for component_id in sorted(result):
        if colours[component_id] == 0:
            visit_component(component_id)
    return result


def _load_semantic_components(
    paths: Any,
    config: Any,
    declarations: list[Any],
    references: dict[str, dict[str, Any]],
    direct: dict[str, set[str]],
    reachable_modules: set[str],
    component_scope_ids: set[str] | None = None,
    component_errors: list[str] | None = None,
) -> dict[str, dict[str, Any]]:
    """Load the semantic registry without turning one bad row into an empty graph.

    Focused admission remains strict.  A whole-tree diagnostic scan, however,
    must keep every independently valid component visible when one concurrently
    drafted row is malformed.  Otherwise one missing field produces thousands
    of fake ``unknown component`` errors and makes the graph operationally
    useless.  In diagnostic mode we deterministically quarantine the exact row
    named by a row-local validation error, report it, and retry the remaining
    registry.  Errors that cannot be attributed to one component remain global
    and fail closed.
    """

    if component_errors is None:
        return _load_semantic_components_once(
            paths,
            config,
            declarations,
            references,
            direct,
            reachable_modules,
            component_scope_ids=component_scope_ids,
        )
    payload = load_json(config.semantic_components_path)
    if not isinstance(payload, dict) or payload.get("schema_version") != 1:
        raise ValidationError("lean-semantic-components.json schema_version must be 1")
    rows = payload.get("components")
    if not isinstance(rows, list):
        raise ValidationError("lean-semantic-components.json.components must be an array")
    remaining = list(rows)
    quarantined: set[str] = set()
    while True:
        try:
            return _load_semantic_components_once(
                paths,
                config,
                declarations,
                references,
                direct,
                reachable_modules,
                component_scope_ids=component_scope_ids,
                component_rows=remaining,
            )
        except ValidationError as exc:
            message = str(exc)
            match = re.search(r"semantic component (SEM-[A-Z0-9][A-Z0-9-]*)", message)
            if match is None:
                raise
            component_id = match.group(1)
            if component_id in quarantined:
                raise
            kept = [
                row
                for row in remaining
                if not (isinstance(row, dict) and row.get("id") == component_id)
            ]
            if len(kept) == len(remaining):
                raise
            quarantined.add(component_id)
            component_errors.append(message)
            remaining = kept


def _component_ids(
    value: Any,
    *,
    label: str,
    components: dict[str, dict[str, Any]],
    allow_empty: bool,
) -> list[str]:
    if not isinstance(value, list) or (not allow_empty and not value):
        qualifier = "a" if allow_empty else "a nonempty"
        raise ValidationError(f"{label} must be {qualifier} sorted component-id array")
    if value != sorted(set(value)) or not all(isinstance(item, str) for item in value):
        raise ValidationError(f"{label} must be sorted and unique")
    unknown = sorted(set(value) - set(components))
    if unknown:
        raise ValidationError(f"{label} names unknown semantic components: {', '.join(unknown)}")
    return list(value)


def _profile_component_ids(
    value: Any,
    *,
    label: str,
    role: str,
    components: dict[str, dict[str, Any]],
) -> list[str]:
    """Normalize one semantic-profile role to one or more component ids.

    Schema-3 initially accepted a single id per role.  Retain that compact
    spelling, but permit a sorted nonempty array when an exact paper object is
    genuinely assembled from several canonical definitions.
    """

    if isinstance(value, str):
        values = [_text(value, label)]
    elif isinstance(value, list):
        values = _component_ids(
            value,
            label=label,
            components=components,
            allow_empty=(role == "normalization"),
        )
    else:
        raise ValidationError(f"{label} must be a component id or nonempty sorted array")
    for component_id in values:
        if component_id not in components:
            raise ValidationError(f"{label} names unknown component {component_id}")
        if role not in components[component_id]["roles"]:
            raise ValidationError(
                f"semantic component {component_id} is not registered for role {role}"
            )
    return values


def atomicity_attestation_contract_sha256(manifest: dict[str, Any]) -> str:
    """Bind an attestation to the complete semantic implementation contract."""

    payload = {
        key: value
        for key, value in manifest.items()
        if key != "adversarial_atomicity_attestation"
    }
    return sha256_bytes(canonical_bytes(payload))


def validate_atomicity_review_is_affirmative(
    *,
    fresh_agent_simulation: str,
    failure_probe: str,
    black_box_audit: str,
    gate_local_review_text: str | None = None,
) -> None:
    """Refuse to turn an explicit negative review into a PASS attestation."""

    supplied_review = "\n".join(
        (fresh_agent_simulation, failure_probe, black_box_audit)
    )
    verdicts = list(_ATOMICITY_REVIEW_VERDICT_PATTERN.finditer(supplied_review))
    if verdicts and verdicts[-1].group(1).casefold() in {
        "fail",
        "failed",
        "reject",
        "rejected",
    }:
        raise ValidationError(
            "atomicity attestation review records a FAIL verdict; return the "
            "contract to its correcting owner instead of signing execution-ready claims"
        )
    if _ATOMICITY_REVIEW_DECISIVE_INVALID_PATTERN.search(supplied_review):
        raise ValidationError(
            "atomicity attestation review explicitly says the current contract is "
            "invalid; return it to its correcting owner"
        )

    if gate_local_review_text is None:
        return
    local_verdicts = list(
        _ATOMICITY_REVIEW_VERDICT_PATTERN.finditer(gate_local_review_text)
    )
    if local_verdicts:
        latest_local_verdict = local_verdicts[-1]
        latest_local_scope = gate_local_review_text[
            latest_local_verdict.end() : latest_local_verdict.end() + 192
        ]
        historical_local_verdict = bool(
            _ATOMICITY_REVIEW_HISTORICAL_VERDICT_SCOPE_PATTERN.search(
                latest_local_scope
            )
        )
        if latest_local_verdict.group(1).casefold() in {
            "fail",
            "failed",
            "reject",
            "rejected",
        } and not historical_local_verdict:
            raise ValidationError(
                "gate-local independent review records a current FAIL verdict; "
                "refusing atomicity attestation"
            )
        if not historical_local_verdict:
            return
    if _ATOMICITY_REVIEW_DECISIVE_INVALID_PATTERN.search(gate_local_review_text):
        raise ValidationError(
            "gate-local independent review explicitly says the current contract is "
            "invalid; refusing atomicity attestation"
        )


def run_atomicity_review_fail_closed_self_check() -> None:
    validate_atomicity_review_is_affirmative(
        fresh_agent_simulation="Instantiate the exact telescope and close the Gate.",
        failure_probe="Reject invalid carrier changes or extra premises.",
        black_box_audit="The current contract is exact and contains no black box.",
        gate_local_review_text="## Review\nVerdict: PASS\nThe Gate is exact.",
    )
    validate_atomicity_review_is_affirmative(
        fresh_agent_simulation="Instantiate the corrected exact telescope.",
        failure_probe="Reject invalid carrier changes or extra premises.",
        black_box_audit="The current corrected contract is exact.",
        gate_local_review_text=(
            "## Prior handoff\nVerdict: FAIL for the previously attested "
            "manifest bytes.\nThe corrected candidate requires a fresh review."
        ),
    )
    rejected_reviews = (
        {
            "black_box_audit": "The current manifest is invalid and must be corrected.",
        },
        {
            "gate_local_review_text": (
                "## Prior review\nVerdict: PASS\n## Current review\nVerdict: **FAIL**"
            ),
        },
    )
    for override in rejected_reviews:
        arguments = {
            "fresh_agent_simulation": "Instantiate the exact telescope.",
            "failure_probe": "Reject changed objects.",
            "black_box_audit": "The Gate is exact.",
            "gate_local_review_text": None,
            **override,
        }
        try:
            validate_atomicity_review_is_affirmative(**arguments)
        except ValidationError:
            continue
        raise ValidationError(
            "atomicity review fail-closed self-check accepted a negative review"
        )


def build_atomicity_attestation(
    manifest: dict[str, Any],
    *,
    reviewer: str,
    reviewed_at_utc: str,
    fresh_agent_simulation: str,
    failure_probe: str,
    black_box_audit: str,
) -> dict[str, Any]:
    validate_atomicity_review_is_affirmative(
        fresh_agent_simulation=fresh_agent_simulation,
        failure_probe=failure_probe,
        black_box_audit=black_box_audit,
    )
    gate_kind = manifest.get("gate_kind")
    if gate_kind not in {"atomic", "composite", "existing-producer"}:
        raise ValidationError(
            "only atomic, composite, or existing-producer gates may be attested execution-ready"
        )
    claims = (
        set(EXISTING_PRODUCER_CLAIMS)
        if gate_kind == "existing-producer"
        else set(COMMON_ATOMICITY_CLAIMS)
    )
    if gate_kind != "existing-producer":
        claims.update(
            ATOMIC_ONLY_ATOMICITY_CLAIMS
            if gate_kind == "atomic"
            else COMPOSITE_ONLY_ATOMICITY_CLAIMS
        )
    result = {
        "protocol_version": ATOMICITY_ATTESTATION_PROTOCOL_VERSION,
        "review_mode": ATOMICITY_ATTESTATION_REVIEW_MODE,
        "statement": (
            EXISTING_PRODUCER_ATTESTATION_STATEMENT
            if gate_kind == "existing-producer"
            else ATOMICITY_ATTESTATION_STATEMENT
        ),
        "reviewer": reviewer.strip(),
        "reviewed_at_utc": reviewed_at_utc.strip(),
        "claims": {claim: True for claim in sorted(claims)},
        "review": {
            "black_box_audit": black_box_audit.strip(),
            "failure_probe": failure_probe.strip(),
            "fresh_agent_simulation": fresh_agent_simulation.strip(),
        },
        "unresolved_risks": [],
        "contract_sha256": atomicity_attestation_contract_sha256(manifest),
    }
    signed_manifest = dict(manifest)
    signed_manifest["adversarial_atomicity_attestation"] = result
    _validate_atomicity_attestation(
        result,
        manifest=signed_manifest,
        gate_kind=gate_kind,
    )
    return result


def _validate_atomicity_attestation(
    value: Any,
    *,
    manifest: dict[str, Any],
    gate_kind: str,
) -> dict[str, Any] | None:
    if gate_kind == "expansion":
        if value is not None:
            raise ValidationError(
                "an expansion gate cannot carry an atomicity attestation; decompose it first"
            )
        return None
    # Decomposition completion and adversarial execution review are distinct
    # lifecycle transitions.  A freshly decomposed atomic/composite node is a
    # valid open planning artifact even before an independent reviewer signs
    # it.  Missing review therefore blocks execution_ready/claims, but must not
    # invalidate the graph or force the parent back into expansion.
    if value is None:
        return None
    if not isinstance(value, dict):
        raise ValidationError(
            "adversarial_atomicity_attestation must be an object when present"
        )
    if value.get("protocol_version") != ATOMICITY_ATTESTATION_PROTOCOL_VERSION:
        raise ValidationError(
            "adversarial_atomicity_attestation.protocol_version must be "
            f"{ATOMICITY_ATTESTATION_PROTOCOL_VERSION}"
        )
    if value.get("review_mode") != ATOMICITY_ATTESTATION_REVIEW_MODE:
        raise ValidationError(
            "adversarial_atomicity_attestation.review_mode must be "
            f"{ATOMICITY_ATTESTATION_REVIEW_MODE}"
        )
    expected_statement = (
        EXISTING_PRODUCER_ATTESTATION_STATEMENT
        if gate_kind == "existing-producer"
        else ATOMICITY_ATTESTATION_STATEMENT
    )
    if value.get("statement") != expected_statement:
        raise ValidationError("adversarial atomicity statement is not the canonical protocol")
    reviewer = _text(value.get("reviewer"), "adversarial_atomicity_attestation.reviewer")
    if len(reviewer) < 5:
        raise ValidationError("atomicity attestation reviewer must be a stable agent or human id")
    reviewed_at = _text(
        value.get("reviewed_at_utc"),
        "adversarial_atomicity_attestation.reviewed_at_utc",
    )
    try:
        timestamp = datetime.fromisoformat(reviewed_at.replace("Z", "+00:00"))
    except ValueError as exc:
        raise ValidationError("atomicity attestation timestamp must be ISO-8601") from exc
    if timestamp.tzinfo is None:
        raise ValidationError("atomicity attestation timestamp must include a UTC offset")

    required_claims = (
        set(EXISTING_PRODUCER_CLAIMS)
        if gate_kind == "existing-producer"
        else set(COMMON_ATOMICITY_CLAIMS)
    )
    if gate_kind != "existing-producer":
        required_claims.update(
            ATOMIC_ONLY_ATOMICITY_CLAIMS
            if gate_kind == "atomic"
            else COMPOSITE_ONLY_ATOMICITY_CLAIMS
        )
    claims = value.get("claims")
    if not isinstance(claims, dict) or set(claims) != required_claims:
        raise ValidationError(
            "atomicity attestation claims must exactly match the current protocol: "
            + ", ".join(sorted(required_claims))
        )
    false_claims = sorted(claim for claim, accepted in claims.items() if accepted is not True)
    if false_claims:
        raise ValidationError(
            "atomicity attestation refuses execution-ready status: "
            + ", ".join(false_claims)
        )

    review = value.get("review")
    if not isinstance(review, dict) or set(review) != ATOMICITY_REVIEW_FIELDS:
        raise ValidationError(
            "atomicity attestation review must contain exactly: "
            + ", ".join(sorted(ATOMICITY_REVIEW_FIELDS))
        )
    for field in sorted(ATOMICITY_REVIEW_FIELDS):
        text = _text(review.get(field), f"adversarial_atomicity_attestation.review.{field}")
        if len(text) < 80:
            raise ValidationError(
                f"atomicity attestation {field} must record a concrete adversarial review"
            )
        if re.match(r"^\s*(?:verdict\s*:\s*)?(?:\*\*)?fail(?:\*\*)?\b", text, re.I):
            raise ValidationError(
                "atomicity attestation review records a FAIL verdict; return the "
                "contract to its correcting owner instead of signing execution-ready claims"
            )
    if value.get("unresolved_risks") != []:
        raise ValidationError(
            "an execution-ready attestation must have no unresolved risks; demote the gate to expansion"
        )
    expected = atomicity_attestation_contract_sha256(manifest)
    if value.get("contract_sha256") != expected:
        raise ValidationError(
            "atomicity attestation contract hash drifted; review and sign the current manifest"
        )
    return {
        "protocol_version": value["protocol_version"],
        "review_mode": value["review_mode"],
        "statement": value["statement"],
        "reviewer": reviewer,
        "reviewed_at_utc": reviewed_at,
        "claims": claims,
        "review": review,
        "unresolved_risks": [],
        "contract_sha256": expected,
    }


def validate_atomicity_attestation(manifest: dict[str, Any]) -> dict[str, Any] | None:
    """Validate the current execution-readiness attestation on one manifest.

    This lightweight public entry point deliberately validates only the
    manifest-local atomicity contract.  It is suitable for operational
    readiness and claim admission, where a whole-project semantic scan would
    turn unrelated concurrent edits into a global stop-the-world barrier.
    """

    gate_kind = manifest.get("gate_kind")
    if not isinstance(gate_kind, str):
        raise ValidationError("gate manifest lacks gate_kind")
    return _validate_atomicity_attestation(
        manifest.get("adversarial_atomicity_attestation"),
        manifest=manifest,
        gate_kind=gate_kind,
    )


def _inside(path: Path, directory: Path) -> bool:
    try:
        path.resolve().relative_to(directory.resolve())
    except ValueError:
        return False
    return True


def _text(value: Any, label: str) -> str:
    if not isinstance(value, str) or not value.strip():
        raise ValidationError(f"{label} must be a nonempty string")
    return value.strip()


def _registry(path: Path, collection: str) -> dict[str, dict[str, Any]]:
    payload = load_json(path)
    if not isinstance(payload, dict) or payload.get("schema_version") != 1:
        raise ValidationError(f"{path.name} schema_version must be 1")
    rows = payload.get(collection)
    if not isinstance(rows, list):
        raise ValidationError(f"{path.name}.{collection} must be an array")
    result: dict[str, dict[str, Any]] = {}
    for row in rows:
        if not isinstance(row, dict) or not isinstance(row.get("id"), str):
            raise ValidationError(f"{path.name}.{collection} entry is malformed")
        if row["id"] in result:
            raise ValidationError(f"duplicate {collection} id: {row['id']}")
        result[row["id"]] = row
    return result


def _verify_reference(root: Path, reference_id: str, item: dict[str, Any]) -> None:
    path = resolve_inside(root, _text(item.get("path"), f"reference {reference_id}.path"), must_exist=True)
    expected = _text(item.get("sha256"), f"reference {reference_id}.sha256").lower()
    stat = path.stat()
    cache_key = (str(path.resolve()), stat.st_mtime_ns, stat.st_size)
    actual = _FILE_DIGEST_CACHE.get(cache_key)
    if actual is None:
        actual = sha256_file(path)
        _FILE_DIGEST_CACHE[cache_key] = actual
    if actual != expected:
        raise ValidationError(f"reference {reference_id} evidence hash drifted")
    _text(item.get("locator"), f"reference {reference_id}.locator")


def _status(config: Any) -> dict[str, dict[str, Any]]:
    if not config.entity_status_path.is_file():
        return {}
    payload = load_json(config.entity_status_path)
    if not isinstance(payload, dict) or payload.get("schema_version") != 1:
        raise ValidationError("lean-entity-status.json schema_version must be 1")
    rows = payload.get("entities")
    if not isinstance(rows, dict):
        raise ValidationError("lean-entity-status.json.entities must be an object")
    for entity_id, row in rows.items():
        if not isinstance(entity_id, str) or not isinstance(row, dict):
            raise ValidationError("Lean entity status is malformed")
        if row.get("state") not in {"open", "kernel-only", "needs-correction"}:
            raise ValidationError(f"Lean entity {entity_id} has invalid state")
    return rows


def _is_current_sealed_kernel_dependency(
    paths: Any,
    config: Any,
    *,
    statuses: dict[str, dict[str, Any]],
    entity_id: str,
    focus_entity_id: str | None,
    manifest: Path,
    unit_dir: Path,
    entry_module: str,
    planned_close: str,
    semantic_fingerprint: str,
) -> bool:
    """Whether a focused dependency is sealed by current kernel evidence.

    A parent consumes the checked close theorem and importable artifact, not
    the child's internal proof plan.  New validators must not retroactively
    reopen that plan while every receipt-pinned input remains current.  Any
    receipt, source, check, manifest, or artifact drift returns ``False`` and
    leaves the ordinary fail-closed validation path in force.
    """

    if focus_entity_id is None or entity_id == focus_entity_id:
        return False
    status = statuses.get(entity_id)
    if not isinstance(status, dict) or status.get("state") != "kernel-only":
        return False
    evidence = status.get("kernel_evidence")
    if not isinstance(evidence, dict):
        return False
    try:
        if status.get("close_declaration") != planned_close:
            return False
        receipt = resolve_inside(
            paths.root,
            _text(evidence.get("receipt_path"), "receipt_path"),
            must_exist=True,
        )
        if not _inside(receipt, unit_dir):
            return False
        if sha256_file(receipt) != _text(
            evidence.get("receipt_sha256"), "receipt_sha256"
        ).lower():
            return False
        payload = load_json_stable(receipt)
        if not isinstance(payload, dict):
            return False
        if payload.get("entity_id") != entity_id:
            return False
        if payload.get("close_declaration") != planned_close:
            return False
        if payload.get("manifest_sha256") != sha256_file(manifest):
            return False
        if payload.get("semantic_fingerprint") != semantic_fingerprint:
            return False
        validate_kernel_receipt_contract(
            project_root=paths.root,
            lean_root=config.lean_root,
            checks_path=paths.checks,
            entry_module=entry_module,
            receipt_payload=payload,
            allowed_lake_build_roots=config.allowed_lake_build_roots,
        )
    except (ValidationError, OSError, json.JSONDecodeError):
        return False
    return True


def _implementation_dependencies_align(
    planned_dependencies: list[str],
    derived_dependencies: set[str],
    *,
    sealed_kernel_dependency: bool,
) -> bool:
    """Compare proof dependencies without reopening a receipt-sealed child.

    A current receipt pins every source, manifest, formalization check, and
    importable artifact of a sealed dependency.  Parser or validator upgrades
    must therefore not reopen its internal dependency plan: any newly derived
    representation is metadata about the same pinned source.  Unsealed
    entities still use exact comparison and remain fail-closed.
    """

    if sealed_kernel_dependency:
        return True
    return sorted(derived_dependencies) == planned_dependencies


def _plan_lock(config: Any) -> dict[str, Any] | None:
    if not config.plan_lock_path.is_file():
        return None
    payload = load_json_stable(config.plan_lock_path)
    if not isinstance(payload, dict) or payload.get("schema_version") != 1:
        raise ValidationError("lean-plan-lock.json schema_version must be 1")
    if not isinstance(payload.get("root_entities"), list) or not payload["root_entities"]:
        raise ValidationError("lean-plan-lock.json.root_entities must be nonempty")
    if not isinstance(payload.get("manifests"), dict):
        raise ValidationError("lean-plan-lock.json.manifests must be an object")
    if not isinstance(payload.get("semantic_components_sha256"), str):
        raise ValidationError(
            "lean-plan-lock.json.semantic_components_sha256 must pin the component registry"
        )
    contracts = payload.get("entity_contracts")
    if contracts is not None and (
        not isinstance(contracts, dict)
        or not all(isinstance(key, str) and isinstance(row, dict) for key, row in contracts.items())
    ):
        raise ValidationError("lean-plan-lock.json.entity_contracts must be an object")
    component_hashes = payload.get("semantic_component_sha256s")
    if component_hashes is not None and (
        not isinstance(component_hashes, dict)
        or not all(
            isinstance(key, str) and isinstance(digest, str)
            for key, digest in component_hashes.items()
        )
    ):
        raise ValidationError(
            "lean-plan-lock.json.semantic_component_sha256s must be a hash map"
        )
    return payload


def _claim_scope_plan_lock(scope_snapshot: dict[str, Any]) -> dict[str, Any]:
    """Build the exact frozen cone carried by one active work claim.

    A focused build is authorized by this immutable claim snapshot, not by a
    later whole-project lock generation that may be changing concurrently.
    Live manifests and component rows are still compared against every hash in
    the snapshot below, so this isolates ambient refreezes without weakening
    true-drift detection.
    """

    entity_id = scope_snapshot.get("entity_id")
    target = scope_snapshot.get("target_contract")
    dependencies = scope_snapshot.get("dependency_contracts")
    component_hashes = scope_snapshot.get("semantic_component_sha256s")
    if (
        not isinstance(entity_id, str)
        or not entity_id
        or not isinstance(target, dict)
        or not isinstance(dependencies, dict)
        or not all(
            isinstance(key, str) and isinstance(value, dict)
            for key, value in dependencies.items()
        )
        or not isinstance(component_hashes, dict)
        or not all(
            isinstance(key, str) and isinstance(value, str)
            for key, value in component_hashes.items()
        )
    ):
        raise ValidationError("active Lean claim has an invalid scope snapshot")
    contracts = {entity_id: target, **dependencies}
    manifests: dict[str, str] = {}
    for contract_id, contract in contracts.items():
        path = contract.get("manifest")
        digest = contract.get("manifest_sha256")
        if not isinstance(path, str) or not path or not isinstance(digest, str):
            raise ValidationError(
                f"active Lean claim lacks a pinned manifest: {contract_id}"
            )
        manifests[path] = digest
    return {
        "schema_version": 1,
        "root_entities": [entity_id],
        "manifests": manifests,
        "entity_contracts": contracts,
        "semantic_component_sha256s": component_hashes,
        "semantic_components_sha256": "claim-scoped",
        "plan_sha256": scope_snapshot.get("plan_sha256"),
        "frozen_at": scope_snapshot.get("frozen_at"),
    }


def _locked_entity_closure(lock: dict[str, Any], entity_id: str) -> set[str] | None:
    contracts = lock.get("entity_contracts")
    if not isinstance(contracts, dict) or entity_id not in contracts:
        return None
    closure: set[str] = set()
    queue = deque([entity_id])
    while queue:
        current = queue.popleft()
        if current in closure:
            continue
        row = contracts.get(current)
        if not isinstance(row, dict):
            raise ValidationError(f"frozen entity contract is missing: {current}")
        dependencies = row.get("depends_on")
        if not isinstance(dependencies, list) or not all(
            isinstance(item, str) for item in dependencies
        ):
            raise ValidationError(f"frozen entity contract has invalid dependencies: {current}")
        closure.add(current)
        queue.extend(dependencies)
    return closure


def _raw_semantic_component_hashes(
    config: Any, component_scope_ids: set[str] | None = None
) -> dict[str, str]:
    payload = load_json_stable(config.semantic_components_path)
    rows = payload.get("components") if isinstance(payload, dict) else None
    if not isinstance(rows, list):
        raise ValidationError("lean-semantic-components.json.components must be an array")
    result: dict[str, str] = {}
    for row in rows:
        if component_scope_ids is not None:
            if not isinstance(row, dict) or row.get("id") not in component_scope_ids:
                continue
        if not isinstance(row, dict) or not isinstance(row.get("id"), str):
            raise ValidationError("lean semantic component registry entry is malformed")
        result[row["id"]] = sha256_bytes(canonical_bytes(row))
    return result


def _fingerprint(definition: dict[str, Any]) -> str:
    profile = definition["semantic_profile"]
    return sha256_bytes(
        canonical_bytes(
            {
                "statement": definition["statement"].strip(),
                "variables": definition["variables"].strip(),
                "object": profile["object"].strip(),
                "scope": profile["scope"].strip(),
                "normalization": profile["normalization"].strip(),
                "component_ids": profile["component_ids"],
            }
        )
    )


def _dependency_cone(
    start: str,
    direct: dict[str, set[str]],
    *,
    stop_at: set[str] | None = None,
) -> set[str]:
    seen: set[str] = set()
    queue = deque([start])
    boundaries = stop_at or set()
    while queue:
        name = queue.popleft()
        if name in seen:
            continue
        seen.add(name)
        if name != start and name in boundaries:
            continue
        queue.extend(direct.get(name, ()))
    return seen


def _sealed_child_gate_implementation_cone(
    entity: dict[str, Any],
    entity_index: dict[str, dict[str, Any]],
    direct: dict[str, set[str]],
) -> set[str]:
    """Return exact Gate-interface declarations sealed by child receipts."""

    cone: set[str] = set()
    for dependency_id in entity.get("depends_on", []):
        child = entity_index.get(dependency_id)
        if not isinstance(child, dict) or not child.get("sealed_kernel_dependency"):
            continue
        gate_declaration = child.get("gate_declaration")
        if isinstance(gate_declaration, str) and gate_declaration:
            cone.update(_dependency_cone(gate_declaration, direct))
    return cone


def _proof_dependency_frontier(
    start: str,
    direct: dict[str, set[str]],
    *,
    declarations_by_name: dict[str, Any],
    local_modules: set[str],
    stop_at: set[str],
) -> set[str]:
    """Return local implementation closure plus directly referenced externals.

    Imported library declarations are sealed evidence boundaries.  A focused
    gate must explicitly register every external declaration it references,
    but it must not recursively register that declaration's already-kernelized
    implementation closure.  Stopping at the first external edge preserves
    fail-closed direct-reference checking and avoids attributing an imported
    module's entire visible theory to a tiny close theorem.
    """

    seen: set[str] = set()
    queue = deque([start])
    while queue:
        name = queue.popleft()
        if name in seen:
            continue
        seen.add(name)
        if name != start:
            if name in stop_at:
                continue
            declaration = declarations_by_name.get(name)
            if declaration is not None and declaration.module not in local_modules:
                continue
        queue.extend(direct.get(name, ()))
    return seen


def _local_semantic_dependency_cone(
    semantic_declarations: list[str],
    direct: dict[str, set[str]],
    *,
    proof_boundaries: set[str],
    local_names: set[str],
) -> set[str]:
    """Return only gate-local declarations consumed by reviewed semantic outputs."""

    result: set[str] = set()
    for semantic_declaration in semantic_declarations:
        result.update(
            _dependency_cone(
                semantic_declaration,
                direct,
                stop_at=proof_boundaries,
            )
            & local_names
        )
    return result


def _component_producer_dependencies(
    component_ids: set[str],
    components: dict[str, dict[str, Any]],
    *,
    current_entity_id: str,
) -> set[str]:
    """Return producers of the registered components used by an interface."""

    return {
        producer_entity_id
        for component_id in component_ids
        if component_id in components
        for producer_entity_id in [components[component_id].get("producer_entity_id")]
        if isinstance(producer_entity_id, str)
        and producer_entity_id
        and producer_entity_id != current_entity_id
    }


def _interface_component_dependency_entities(
    component_ids: set[str],
    components: dict[str, dict[str, Any]],
    *,
    direct_dependency_ids: list[str],
    entity_index: dict[str, dict[str, Any]],
    current_entity_id: str,
) -> set[str]:
    """Normalize re-exported interface components to a declared child.

    If a direct child already carries a component in its frozen semantic
    closure, the parent depends on that child rather than simultaneously on
    every transitive component producer.  Components outside every declared
    child closure still resolve to their own producer and remain fail-closed.
    """

    result: set[str] = set()
    covered_component_ids: set[str] = set()
    for dependency_id in direct_dependency_ids:
        dependency = entity_index.get(dependency_id)
        if dependency is None:
            continue
        dependency_component_ids = set(
            dependency.get("semantic_component_closure_ids", [])
        )
        if component_ids & dependency_component_ids:
            result.add(dependency_id)
            covered_component_ids.update(dependency_component_ids)
    result.update(
        _component_producer_dependencies(
            component_ids - covered_component_ids,
            components,
            current_entity_id=current_entity_id,
        )
    )
    return result


def _declaration_parameter_prefix(declaration: Any) -> str:
    """Return the literal binder prefix between a declaration name and result colon.

    Gate close declarations are deliberately required to repeat the gate's
    parameter binders verbatim.  This inexpensive syntactic invariant prevents
    a theorem with one extra proof hypothesis from masquerading as a
    premise-free producer.  It also gives agents a stable, generated interface
    convention instead of asking the scanner to reconstruct Lean's elaborated
    binder telescope.
    """

    header = _declaration_signature_text(declaration)
    # ``lean_graph._declarations`` preserves source bytes from the start of
    # the regex match.  Because that regex begins with ``^\s*`` over a copy in
    # which comments are blanked, the corresponding original block can start
    # with a doc comment.  Searching the raw header would either reject that
    # legal declaration or, worse, accept declaration-like text inside the
    # comment.  Mask comments and strings with position-preserving spaces, then
    # locate the actual declaration keyword/name.  ``search`` also correctly
    # steps past Lean modifiers such as ``noncomputable`` and ``private``.
    chars = list(header)
    block_depth = 0
    in_line_comment = False
    in_string = False
    escaped = False
    index = 0
    while index < len(header):
        if in_line_comment:
            if chars[index] == "\n":
                in_line_comment = False
            else:
                chars[index] = " "
            index += 1
            continue
        if block_depth:
            if header.startswith("/-", index):
                chars[index] = chars[index + 1] = " "
                block_depth += 1
                index += 2
                continue
            if header.startswith("-/", index):
                chars[index] = chars[index + 1] = " "
                block_depth -= 1
                index += 2
                continue
            if chars[index] != "\n":
                chars[index] = " "
            index += 1
            continue
        if in_string:
            if chars[index] != "\n":
                chars[index] = " "
            if escaped:
                escaped = False
            elif header[index] == "\\":
                escaped = True
            elif header[index] == '"':
                in_string = False
            index += 1
            continue
        if header.startswith("--", index):
            chars[index] = chars[index + 1] = " "
            in_line_comment = True
            index += 2
            continue
        if header.startswith("/-", index):
            chars[index] = chars[index + 1] = " "
            block_depth = 1
            index += 2
            continue
        if chars[index] == '"':
            chars[index] = " "
            in_string = True
        index += 1
    masked_header = "".join(chars)
    match = re.search(
        r"(?:abbrev|class|def|inductive|lemma|structure|theorem)\s+"
        + re.escape(declaration.short_name)
        + r"\b",
        masked_header,
    )
    if match is None:
        raise ValidationError(
            f"cannot parse declaration binder prefix: {declaration.name}"
        )
    remainder = header[match.end() :]
    depths = {"(": 0, "[": 0, "{": 0}
    closing = {")": "(", "]": "[", "}": "{"}
    for index, char in enumerate(remainder):
        if char in depths:
            depths[char] += 1
        elif char in closing:
            opener = closing[char]
            depths[opener] = max(0, depths[opener] - 1)
        elif char == ":" and not any(depths.values()):
            return " ".join(remainder[:index].split())
    raise ValidationError(f"declaration has no result colon: {declaration.name}")


def _validate_recipe(
    recipe: Any,
    *,
    entity_id: str,
    dependencies: list[str],
    dependency_components: dict[str, list[str]],
    basis: list[dict[str, Any]],
    foundation_declarations: list[str],
    components: dict[str, dict[str, Any]],
    declarations_by_name: dict[str, Any],
    target_component_ids: list[str],
    references: dict[str, dict[str, Any]],
    planned_close: str,
    gate_declaration: str,
    root: Path,
    structured: bool,
    legacy_string_side_conditions_reviewed: bool = False,
    gate_kind: str | None = None,
    focus_entity_id: str | None = None,
    proof_closure_proposal_entity_id: str | None = None,
    proof_closure_proposal_claim_mode: str | None = None,
) -> list[dict[str, Any]]:
    if not isinstance(recipe, list) or not recipe:
        raise ValidationError("proof_contract.recipe must be a nonempty array")
    empty_recipe_bootstrap = _allow_proof_closure_empty_recipe_bootstrap(
        proposal_claim_mode=proof_closure_proposal_claim_mode,
        proposal_entity_id=proof_closure_proposal_entity_id,
        focus_entity_id=focus_entity_id,
        manifest_entity_id=entity_id,
        gate_kind=gate_kind or "",
        dependencies=dependencies,
        assembly_basis=basis,
        foundation_declarations=foundation_declarations,
        recipe=recipe,
        legacy_string_side_conditions_reviewed=(
            legacy_string_side_conditions_reviewed
        ),
    )
    seen_steps: set[str] = set()
    used_inputs: set[str] = set()
    result: list[dict[str, Any]] = []
    required_initial = {
        *(f"entity:{entity_id}" for entity_id in dependencies),
        *(f"basis:{row['declaration']}" for row in basis),
        *(f"foundation:{name}" for name in foundation_declarations),
    }
    basis_inherited_sources = _recipe_basis_inherited_sources(basis)
    component_basis_sources = _recipe_basis_component_sources(basis)
    allowed_initial = required_initial | set(component_basis_sources)
    source_components: dict[str, list[str]] = {
        **{
            f"entity:{entity_id}": dependency_components.get(entity_id, [])
            for entity_id in dependencies
        },
        **{
            f"basis:{row['declaration']}": row["component_ids"]
            for row in basis
        },
        **{
            source: [source.removeprefix("component:")]
            for source in component_basis_sources
        },
        **{f"foundation:{name}": [] for name in foundation_declarations},
    }
    vague = {"standard argument", "routine", "similarly", "obvious", "by calculation"}
    for number, row in enumerate(recipe):
        if not isinstance(row, dict):
            raise ValidationError(f"proof recipe step {number} must be an object")
        step_id = _text(row.get("id"), f"proof recipe step {number}.id")
        if step_id in seen_steps:
            raise ValidationError(f"duplicate proof recipe step id {step_id}")
        operation = _text(row.get("operation"), f"proof recipe step {step_id}.operation")
        transformation = _text(
            row.get("transformation"), f"proof recipe step {step_id}.transformation"
        )
        output = _text(row.get("output"), f"proof recipe step {step_id}.output")
        if structured:
            operation_kind = _text(
                row.get("operation_kind"),
                f"proof recipe step {step_id}.operation_kind",
            )
            if operation_kind not in ATOMIC_OPERATION_KINDS:
                raise ValidationError(
                    f"proof recipe step {step_id}.operation_kind must be one of "
                    + ", ".join(sorted(ATOMIC_OPERATION_KINDS))
                )
            output_type = _text(
                row.get("output_type"), f"proof recipe step {step_id}.output_type"
            )
            if DECLARATION_NAME_RE.fullmatch(output_type):
                resolvable = output_type in declarations_by_name or output_type in {
                    gate_declaration,
                    planned_close,
                }
                prefix = output_type
                while not resolvable and "." in prefix:
                    prefix = prefix.rsplit(".", 1)[0]
                    resolvable = prefix in declarations_by_name
                if not resolvable:
                    raise ValidationError(
                        f"proof recipe step {step_id}.output_type names no Lean declaration: "
                        f"{output_type}"
                    )
        else:
            operation_kind = None
            output_type = None
        if any(value.lower() in vague for value in (operation, transformation, output)):
            raise ValidationError(f"proof recipe step {step_id} is too vague")
        exact_transform_declaration = bool(
            DECLARATION_NAME_RE.fullmatch(transformation)
            and (
                transformation in declarations_by_name
                or "." in transformation
            )
        )
        if (
            len(transformation) < 24 and not exact_transform_declaration
        ) or len(output) < 12:
            raise ValidationError(
                f"proof recipe step {step_id} must state a concrete transformation and output"
            )
        uses = row.get("uses")
        if not isinstance(uses, list) or (not uses and not empty_recipe_bootstrap) or not all(
            isinstance(item, str) and item for item in uses
        ):
            raise ValidationError(f"proof recipe step {step_id}.uses must be nonempty")
        if uses != sorted(set(uses)):
            raise ValidationError(f"proof recipe step {step_id}.uses must be sorted and unique")
        allowed = allowed_initial | {f"step:{item}" for item in seen_steps}
        unknown = sorted(set(uses) - allowed)
        if unknown:
            raise ValidationError(
                f"proof recipe step {step_id} uses unavailable inputs: {', '.join(unknown)}"
            )
        used_inputs.update(uses)
        used_inputs.update(
            inherited_source
            for source in uses
            for inherited_source in (
                component_basis_sources[source]
                if source in component_basis_sources
                else basis_inherited_sources.get(source, ())
            )
        )
        if structured:
            prose = " ".join((operation, transformation, output)).lower()
            hidden = sorted(phrase for phrase in UNRESOLVED_PROOF_PHRASES if phrase in prose)
            if hidden:
                raise ValidationError(
                    f"proof recipe step {step_id} contains unresolved proof language: "
                    + ", ".join(hidden)
                    + "; introduce an expansion gate"
                )
            bindings_raw = row.get("bindings")
            if not isinstance(bindings_raw, list) or (
                not bindings_raw and not empty_recipe_bootstrap
            ):
                raise ValidationError(
                    f"proof recipe step {step_id}.bindings must bind every input"
                )
            bindings: list[dict[str, str]] = []
            binding_sources: list[str] = []
            for binding_number, binding in enumerate(bindings_raw):
                if not isinstance(binding, dict):
                    raise ValidationError(
                        f"proof recipe step {step_id}.bindings[{binding_number}] must be an object"
                    )
                source = _text(
                    binding.get("source"),
                    f"proof recipe step {step_id}.bindings[{binding_number}].source",
                )
                if source not in uses:
                    raise ValidationError(
                        f"proof recipe step {step_id} binds unused source {source}"
                    )
                instantiation = _text(
                    binding.get("instantiation"),
                    f"proof recipe step {step_id}.bindings[{binding_number}].instantiation",
                )
                vague_instantiations = sorted(
                    phrase
                    for phrase in VAGUE_INSTANTIATION_PHRASES
                    if phrase in instantiation.lower()
                )
                if vague_instantiations:
                    raise ValidationError(
                        f"proof recipe step {step_id} has a non-executable variable binding: "
                        + ", ".join(vague_instantiations)
                    )
                bindings.append(
                    {
                        "source": source,
                        "role": _text(
                            binding.get("role"),
                            f"proof recipe step {step_id}.bindings[{binding_number}].role",
                        ),
                        "instantiation": instantiation,
                    }
                )
                binding_sources.append(source)
            if binding_sources != sorted(set(binding_sources)):
                raise ValidationError(
                    f"proof recipe step {step_id}.bindings sources must be sorted and unique"
                )
            if set(binding_sources) != set(uses):
                missing_bindings = sorted(set(uses) - set(binding_sources))
                raise ValidationError(
                    f"proof recipe step {step_id} leaves inputs unbound: "
                    + ", ".join(missing_bindings)
                )
            conditions_raw = row.get("side_conditions")
            if not isinstance(conditions_raw, list):
                raise ValidationError(
                    f"proof recipe step {step_id}.side_conditions must be an array"
                )
            side_conditions: list[dict[str, Any]] = []
            available_dischargers = set(uses) | {
                *(f"step:{item}" for item in seen_steps),
                *STRUCTURED_SIDE_CONDITION_DISCHARGERS,
            }
            for condition_number, condition in enumerate(conditions_raw):
                if isinstance(condition, str):
                    if not legacy_string_side_conditions_reviewed:
                        raise ValidationError(
                            f"proof recipe step {step_id}.side_conditions[{condition_number}] "
                            "uses an unsigned legacy string"
                        )
                    side_conditions.append(
                        {
                            "condition": _text(
                                condition,
                                f"proof recipe step {step_id}.side_conditions[{condition_number}]",
                            ),
                            "reviewer_bound_legacy": True,
                        }
                    )
                    continue
                if not isinstance(condition, dict):
                    raise ValidationError(
                        f"proof recipe step {step_id}.side_conditions[{condition_number}] must be an object"
                    )
                discharged_by = _text(
                    condition.get("discharged_by"),
                    f"proof recipe step {step_id}.side_conditions[{condition_number}].discharged_by",
                )
                if discharged_by not in available_dischargers:
                    raise ValidationError(
                        f"proof recipe step {step_id} has unbound side-condition evidence "
                        f"{discharged_by}"
                    )
                side_conditions.append(
                    {
                        "condition": _text(
                            condition.get("condition"),
                            f"proof recipe step {step_id}.side_conditions[{condition_number}].condition",
                        ),
                        "discharged_by": discharged_by,
                    }
                )

            output_component_ids = _component_ids(
                row.get("output_component_ids"),
                label=f"proof recipe step {step_id}.output_component_ids",
                components=components,
                allow_empty=False,
            )
            input_component_ids = sorted(
                {
                    component_id
                    for source in uses
                    for component_id in source_components.get(source, [])
                }
            )
            transports_raw = row.get("semantic_transports")
            if not isinstance(transports_raw, list):
                raise ValidationError(
                    f"proof recipe step {step_id}.semantic_transports must be an array"
                )
            transports: list[dict[str, str]] = []
            transport_targets: list[str] = []
            transport_pairs: list[tuple[str, str]] = []
            for transport_number, transport in enumerate(transports_raw):
                if not isinstance(transport, dict):
                    raise ValidationError(
                        f"proof recipe step {step_id}.semantic_transports[{transport_number}] "
                        "must be an object"
                    )
                source_component_id = _text(
                    transport.get("source_component_id"),
                    f"proof recipe step {step_id}.semantic_transports[{transport_number}].source_component_id",
                )
                target_component_id = _text(
                    transport.get("target_component_id"),
                    f"proof recipe step {step_id}.semantic_transports[{transport_number}].target_component_id",
                )
                evidence = _text(
                    transport.get("evidence"),
                    f"proof recipe step {step_id}.semantic_transports[{transport_number}].evidence",
                )
                if source_component_id not in input_component_ids:
                    raise ValidationError(
                        f"proof recipe step {step_id} transports unavailable component "
                        f"{source_component_id}"
                    )
                if target_component_id not in output_component_ids:
                    raise ValidationError(
                        f"proof recipe step {step_id} transport target is not an output component: "
                        f"{target_component_id}"
                    )
                if source_component_id == target_component_id:
                    raise ValidationError(
                        f"proof recipe step {step_id} has a vacuous semantic transport"
                    )
                if not evidence.startswith("basis:") or evidence not in uses:
                    raise ValidationError(
                        f"proof recipe step {step_id} semantic transport must use a basis theorem "
                        f"consumed by the step: {evidence}"
                    )
                evidence_name = evidence.removeprefix("basis:")
                evidence_declaration = declarations_by_name.get(evidence_name)
                if evidence_declaration is None:
                    raise ValidationError(
                        f"semantic transport evidence must be a local Lean declaration: {evidence_name}"
                    )
                source_declaration = declarations_by_name[
                    components[source_component_id]["declaration"]
                ]
                target_declaration = declarations_by_name[
                    components[target_component_id]["declaration"]
                ]
                if not _signature_mentions(
                    evidence_declaration, source_declaration, direct=direct
                ) or not _signature_mentions(
                    evidence_declaration, target_declaration, direct=direct
                ):
                    raise ValidationError(
                        f"semantic transport {evidence_name} signature does not bind both "
                        f"{source_component_id} and {target_component_id}"
                    )
                transports.append(
                    {
                        "source_component_id": source_component_id,
                        "target_component_id": target_component_id,
                        "evidence": evidence,
                    }
                )
                transport_targets.append(target_component_id)
                transport_pairs.append((source_component_id, target_component_id))
            if transport_pairs != sorted(set(transport_pairs)):
                raise ValidationError(
                    f"proof recipe step {step_id}.semantic_transports must be sorted and unique"
                )
            added_components = sorted(set(output_component_ids) - set(input_component_ids))
            produced_components = {
                component_id
                for component_id in added_components
                if (
                    components[component_id]["evidence_kind"]
                    in GATE_OUTPUT_EVIDENCE_KINDS
                    and components[component_id]["producer_entity_id"] == entity_id
                )
                or (
                    component_id in target_component_ids
                    and components[component_id]["evidence_kind"] == "lean-definition"
                )
            }
            transported_components = set(transport_targets)
            if set(added_components) != produced_components | transported_components:
                missing_transport = sorted(
                    set(added_components) - produced_components - transported_components
                )
                redundant_transport = sorted(set(transport_targets) - set(added_components))
                detail: list[str] = []
                if missing_transport:
                    detail.append("missing=" + ",".join(missing_transport))
                if redundant_transport:
                    detail.append("redundant=" + ",".join(redundant_transport))
                raise ValidationError(
                    f"proof recipe step {step_id} semantic component closure failed ("
                    + "; ".join(detail)
                    + ")"
                )
        else:
            bindings = []
            side_conditions = _text(
                row.get("side_conditions"), f"proof recipe step {step_id}.side_conditions"
            )
            output_component_ids = []
            transports = []
        reference_id = _text(
            row.get("reference_id"), f"proof recipe step {step_id}.reference_id"
        )
        if reference_id not in references:
            raise ValidationError(f"proof recipe step {step_id} has unknown reference {reference_id}")
        _verify_reference(root, reference_id, references[reference_id])
        produces = row.get("produces")
        if number == len(recipe) - 1 and produces != planned_close:
            raise ValidationError(
                f"final proof recipe step must produce {planned_close}"
            )
        if produces is not None and not isinstance(produces, str):
            raise ValidationError(f"proof recipe step {step_id}.produces must be a string")
        seen_steps.add(step_id)
        source_components[f"step:{step_id}"] = output_component_ids
        result.append(
            {
                "id": step_id,
                "operation": operation,
                "operation_kind": operation_kind,
                "uses": uses,
                "bindings": bindings,
                "transformation": transformation,
                "output": output,
                "output_type": output_type,
                "output_component_ids": output_component_ids,
                "semantic_transports": transports,
                "side_conditions": side_conditions,
                "reference_id": reference_id,
                "produces": produces,
            }
        )
    required = required_initial
    missing = sorted(required - used_inputs)
    if missing:
        raise ValidationError(
            "proof recipe never consumes planned inputs: " + ", ".join(missing)
        )
    _validate_final_recipe_component_contract(
        entity_id=entity_id,
        final_output_component_ids=result[-1]["output_component_ids"],
        target_component_ids=target_component_ids,
        components=components,
        component_alias_mode=any(
            source in component_basis_sources
            for step in result
            for source in step["uses"]
        )
        or empty_recipe_bootstrap,
    )
    return result


def _recipe_basis_inherited_sources(
    basis: list[dict[str, Any]],
) -> dict[str, tuple[str, ...]]:
    """Return exactly the parser-verified signature inputs inherited by each basis."""

    basis_declarations = {row["declaration"] for row in basis}
    return {
        f"basis:{row['declaration']}": (
            f"basis:{row['declaration']}",
            *(
                (
                    f"basis:{name}"
                    if name in basis_declarations
                    else f"foundation:{name}"
                )
                for name in row.get("signature_foundation_declarations", [])
            ),
        )
        for row in basis
    }


def _recipe_basis_component_sources(
    basis: list[dict[str, Any]],
) -> dict[str, tuple[str, ...]]:
    """Expose only uniquely basis-bound components as direct recipe inputs.

    A ``component:SEM-...`` source is an alias for the already validated
    assembly-basis row that pins the component's declaration and hash.  It must
    never make an unbound target/self-output component available, and an
    ambiguously bound component must continue to require an explicit
    ``basis:<declaration>`` source.
    """

    inherited_by_basis = _recipe_basis_inherited_sources(basis)
    owners: dict[str, list[tuple[str, ...]]] = {}
    for row in basis:
        basis_source = f"basis:{row['declaration']}"
        for component_id in row["component_ids"]:
            owners.setdefault(f"component:{component_id}", []).append(
                inherited_by_basis[basis_source]
            )
    return {
        source: basis_sources[0]
        for source, basis_sources in owners.items()
        if len(basis_sources) == 1
    }


def _validate_final_recipe_component_contract(
    *,
    entity_id: str,
    final_output_component_ids: list[str],
    target_component_ids: list[str],
    components: dict[str, dict[str, Any]],
    component_alias_mode: bool,
) -> None:
    """Validate exact outputs while separating basis-bound context from results."""

    if not final_output_component_ids:
        raise ValidationError(
            "final proof recipe step must expose at least one semantic component"
        )
    if not component_alias_mode:
        if final_output_component_ids != target_component_ids:
            raise ValidationError(
                "final proof recipe step semantic components differ from the gate target: "
                f"expected={target_component_ids}, actual={final_output_component_ids}"
            )
        return
    unexpected = sorted(
        set(final_output_component_ids) - set(target_component_ids)
    )
    if unexpected:
        raise ValidationError(
            "final proof recipe step exposes components outside the gate target: "
            + ", ".join(unexpected)
        )
    required_self_outputs = {
        component_id
        for component_id in target_component_ids
        if components[component_id]["evidence_kind"] in GATE_OUTPUT_EVIDENCE_KINDS
        and components[component_id]["producer_entity_id"] == entity_id
    }
    missing_self_outputs = sorted(
        required_self_outputs - set(final_output_component_ids)
    )
    if missing_self_outputs:
        raise ValidationError(
            "final proof recipe step omits self-produced target components: "
            + ", ".join(missing_self_outputs)
        )


def _recipe_declares_own_close_output(
    planned_close: str, declared_recipe_outputs: set[str | None]
) -> bool:
    """Bind local semantic declarations only to this entity's planned close."""

    return planned_close in declared_recipe_outputs


def run_recipe_basis_component_source_self_check() -> None:
    """Regression-check fail-closed component aliases for proof recipes."""

    quarantine_bridge = {
        "entity_state": "needs-correction",
        "entity_id": "ENT-SELF-CHECK",
        "focus_entity_id": "ENT-SELF-CHECK",
        "proposal_entity_id": "ENT-SELF-CHECK",
        "proposal_claim_mode": "correction",
        "validated_attestation_baseline_entity_ids": {"ENT-SELF-CHECK"},
    }
    if not _allow_focused_proof_closure_correction_quarantine(
        **quarantine_bridge
    ):
        raise ValidationError(
            "proof-closure quarantine self-check rejected an exact validated bridge"
        )
    for field, replacement in (
        ("entity_state", "open"),
        ("focus_entity_id", "ENT-OTHER"),
        ("proposal_entity_id", "ENT-OTHER"),
        ("proposal_claim_mode", "kernelization"),
        ("validated_attestation_baseline_entity_ids", set()),
    ):
        tampered = {**quarantine_bridge, field: replacement}
        if _allow_focused_proof_closure_correction_quarantine(**tampered):
            raise ValidationError(
                "proof-closure quarantine self-check admitted a tampered bridge: "
                + field
            )

    pinned = "component:SEM-SELF-CHECK-PINNED"
    unbound = "component:SEM-SELF-CHECK-UNBOUND-TARGET"
    ambiguous = "component:SEM-SELF-CHECK-AMBIGUOUS"
    sources = _recipe_basis_component_sources(
        [
            {
                "declaration": "SelfCheck.first",
                "component_ids": [
                    "SEM-SELF-CHECK-AMBIGUOUS",
                    "SEM-SELF-CHECK-PINNED",
                ],
                "signature_foundation_declarations": ["SelfCheck.Foundation"],
            },
            {
                "declaration": "SelfCheck.second",
                "component_ids": ["SEM-SELF-CHECK-AMBIGUOUS"],
            },
        ]
    )
    if sources.get(pinned) != (
        "basis:SelfCheck.first",
        "foundation:SelfCheck.Foundation",
    ):
        raise ValidationError(
            "recipe basis-component self-check rejected a uniquely pinned component "
            "or lost its verified signature foundation"
        )
    if "foundation:SelfCheck.Unrelated" in {
        inherited_source
        for inherited_sources in sources.values()
        for inherited_source in inherited_sources
    }:
        raise ValidationError(
            "recipe basis-component self-check inherited an unrelated foundation"
        )
    if unbound in sources:
        raise ValidationError(
            "recipe basis-component self-check admitted an unbound target component"
        )
    if ambiguous in sources:
        raise ValidationError(
            "recipe basis-component self-check admitted an ambiguously bound component"
        )
    directional_basis = [
        {
            "declaration": "SelfCheck.refinedArithmeticSizes_le",
            "component_ids": ["SEM-SELF-CHECK-DIRECTIONAL-SIZE"],
            "signature_foundation_declarations": [
                "SelfCheck.BufferedMesh",
                "SelfCheck.VerifiedExternal",
            ],
            # This field is intentionally not part of the parser-verified
            # contract and therefore must never be inherited.
            "unverified_foundation_declarations": ["SelfCheck.Unrelated"],
        },
        {
            "declaration": "SelfCheck.BufferedMesh",
            "component_ids": ["SEM-SELF-CHECK-MESH"],
            "signature_foundation_declarations": [],
        },
    ]
    direct_sources = _recipe_basis_inherited_sources(directional_basis)
    expected_directional_sources = (
        "basis:SelfCheck.refinedArithmeticSizes_le",
        "basis:SelfCheck.BufferedMesh",
        "foundation:SelfCheck.VerifiedExternal",
    )
    if direct_sources.get("basis:SelfCheck.refinedArithmeticSizes_le") != (
        expected_directional_sources
    ):
        raise ValidationError(
            "recipe basis-component self-check lost direct-basis signature inheritance "
            "or failed to canonicalize a shadowing assembly basis"
        )
    directional_aliases = _recipe_basis_component_sources(directional_basis)
    if directional_aliases.get("component:SEM-SELF-CHECK-DIRECTIONAL-SIZE") != (
        expected_directional_sources
    ):
        raise ValidationError(
            "recipe basis-component self-check gave direct basis and component alias "
            "different inherited inputs"
        )
    if any(
        "SelfCheck.Unrelated" in inherited
        for inherited_sources in [*direct_sources.values(), *directional_aliases.values()]
        for inherited in inherited_sources
    ):
        raise ValidationError(
            "recipe basis-component self-check inherited an unverified foundation"
        )
    component_contract = {
        "SEM-SELF-CHECK-CONTEXT": {"evidence_kind": "lean-definition"},
        "SEM-SELF-CHECK-OUTPUT": {
            "evidence_kind": "gate-output-definition",
            "producer_entity_id": "ENT-SELF-CHECK",
        },
        "SEM-SELF-CHECK-OUTSIDE": {"evidence_kind": "lean-definition"},
    }
    _validate_final_recipe_component_contract(
        entity_id="ENT-SELF-CHECK",
        final_output_component_ids=["SEM-SELF-CHECK-OUTPUT"],
        target_component_ids=[
            "SEM-SELF-CHECK-CONTEXT",
            "SEM-SELF-CHECK-OUTPUT",
        ],
        components=component_contract,
        component_alias_mode=True,
    )
    for output_ids, label in (
        ([], "empty output"),
        (["SEM-SELF-CHECK-CONTEXT"], "missing self-output"),
        (["SEM-SELF-CHECK-OUTSIDE"], "outside output"),
    ):
        try:
            _validate_final_recipe_component_contract(
                entity_id="ENT-SELF-CHECK",
                final_output_component_ids=output_ids,
                target_component_ids=[
                    "SEM-SELF-CHECK-CONTEXT",
                    "SEM-SELF-CHECK-OUTPUT",
                ],
                components=component_contract,
                component_alias_mode=True,
            )
        except ValidationError:
            pass
        else:
            raise ValidationError(
                f"recipe basis-component self-check accepted {label}"
            )
    try:
        _validate_final_recipe_component_contract(
            entity_id="ENT-SELF-CHECK",
            final_output_component_ids=["SEM-SELF-CHECK-OUTPUT"],
            target_component_ids=[
                "SEM-SELF-CHECK-CONTEXT",
                "SEM-SELF-CHECK-OUTPUT",
            ],
            components=component_contract,
            component_alias_mode=False,
        )
    except ValidationError:
        pass
    else:
        raise ValidationError(
            "recipe basis-component self-check weakened an ordinary recipe contract"
        )
    shadow_filtered_foundations = _recipe_foundation_declarations(
        [],
        [
            {
                "declaration": "SelfCheck.main",
                "signature_foundation_declarations": [
                    "SelfCheck.Carrier",
                    "SelfCheck.External",
                ],
            },
            {
                "declaration": "SelfCheck.Carrier",
                "signature_foundation_declarations": [],
            },
        ],
    )
    if shadow_filtered_foundations != ["SelfCheck.External"]:
        raise ValidationError(
            "recipe basis-component self-check retained a same-FQN assembly basis as "
            "a duplicate foundation or dropped an unrelated external foundation"
        )
    materialized_gate_output = {
        "evidence_kind": "gate-output-definition",
        "materialized": True,
        "declaration": "SelfCheck.materializedOutput",
        "materialization_kind": "semantic-definition",
    }
    unmaterialized_gate_output = {
        "evidence_kind": "gate-output-definition",
        "materialized": False,
        "declaration": None,
        "materialization_kind": None,
    }
    if not _has_reusable_semantic_declaration(materialized_gate_output):
        raise ValidationError(
            "semantic component self-check rejected a materialized gate output dependency"
        )
    if _has_reusable_semantic_declaration(unmaterialized_gate_output):
        raise ValidationError(
            "semantic component self-check admitted an unmaterialized planned gate output"
        )
    close_output = {
        "evidence_kind": "gate-output-definition",
        "planned_declaration": "SelfCheck.Exact_kernelOnly",
    }
    if not _is_exact_producer_gate_dependency(
        close_output,
        "SelfCheck.ExactGate",
        dependency_is_gate=True,
    ):
        raise ValidationError(
            "semantic component self-check rejected the exact producer Gate dependency"
        )
    if not _is_exact_producer_gate_dependency(
        close_output,
        "SelfCheck.Exact_Gate",
        dependency_is_gate=True,
    ):
        raise ValidationError(
            "semantic component self-check rejected the exact underscored producer Gate dependency"
        )
    if _is_exact_producer_gate_dependency(
        close_output,
        "SelfCheck.UnrelatedGate",
        dependency_is_gate=True,
    ):
        raise ValidationError(
            "semantic component self-check admitted an unrelated Gate dependency"
        )
    planned_dependency = ["ENT-SELF-CHECK-SEALED-CHILD"]
    if not _implementation_dependencies_align(
        planned_dependency,
        set(),
        sealed_kernel_dependency=True,
    ):
        raise ValidationError(
            "sealed dependency self-check reopened a receipt-pinned dependency plan"
        )
    if not _implementation_dependencies_align(
        planned_dependency,
        {"ENT-SELF-CHECK-UNEXPECTED"},
        sealed_kernel_dependency=True,
    ):
        raise ValidationError(
            "sealed dependency self-check reopened receipt-pinned source after parser drift"
        )
    if _implementation_dependencies_align(
        planned_dependency,
        set(),
        sealed_kernel_dependency=False,
    ):
        raise ValidationError(
            "unsealed dependency self-check weakened exact dependency alignment"
        )
    declared_outputs: set[str | None] = {
        "SelfCheck.Exact_kernelOnly",
        "SelfCheck.localDefinition",
    }
    if not _recipe_declares_own_close_output(
        "SelfCheck.Exact_kernelOnly", declared_outputs
    ):
        raise ValidationError(
            "semantic declaration self-check lost the entity's planned close output"
        )
    if _recipe_declares_own_close_output(
        "SelfCheck.Unrelated_kernelOnly", declared_outputs
    ):
        raise ValidationError(
            "semantic declaration self-check admitted another entity's close output"
        )


def _recipe_foundation_declarations(
    explicit_foundation_declarations: list[str],
    basis: list[dict[str, Any]],
) -> list[str]:
    """Return foundations not already pinned as assembly bases in this entity."""

    basis_declarations = {row["declaration"] for row in basis}

    return sorted(
        set(explicit_foundation_declarations)
        | {
            declaration_name
            for basis_row in basis
            for declaration_name in basis_row.get(
                "signature_foundation_declarations", []
            )
            if declaration_name not in basis_declarations
        }
    )


def _validate_expansion_contract(
    value: Any,
    *,
    references: dict[str, dict[str, Any]],
    root: Path,
) -> dict[str, Any]:
    if not isinstance(value, dict):
        raise ValidationError("expansion_contract must be an object")
    completion_rule = _text(value.get("completion_rule"), "expansion_contract.completion_rule")
    actions_raw = value.get("unresolved_actions")
    if not isinstance(actions_raw, list) or not actions_raw:
        raise ValidationError("expansion_contract.unresolved_actions must be nonempty")
    actions: list[dict[str, str]] = []
    seen: set[str] = set()
    for number, action in enumerate(actions_raw):
        if not isinstance(action, dict):
            raise ValidationError(f"expansion action {number} must be an object")
        action_id = _text(action.get("id"), f"expansion action {number}.id")
        if action_id in seen:
            raise ValidationError(f"duplicate expansion action id {action_id}")
        reference_id = _text(
            action.get("reference_id"), f"expansion action {action_id}.reference_id"
        )
        if reference_id not in references:
            raise ValidationError(
                f"expansion action {action_id} has unknown reference {reference_id}"
            )
        _verify_reference(root, reference_id, references[reference_id])
        actions.append(
            {
                "id": action_id,
                "question": _text(
                    action.get("question"), f"expansion action {action_id}.question"
                ),
                "reference_id": reference_id,
                "expected_children": _text(
                    action.get("expected_children"),
                    f"expansion action {action_id}.expected_children",
                ),
                "completion_evidence": _text(
                    action.get("completion_evidence"),
                    f"expansion action {action_id}.completion_evidence",
                ),
            }
        )
        seen.add(action_id)
    return {"completion_rule": completion_rule, "unresolved_actions": actions}


def inspect_lean_entities(
    paths: Any,
    config: Any,
    *,
    declarations: list[Any],
    sources: dict[str, dict[str, Any]],
    direct: dict[str, set[str]],
    reachable_modules: set[str],
    staged_paths: set[str],
    staged_only: bool,
    focus_paths: set[str] | None,
    focus_entity_id: str | None,
    allow_focused_kernel_only: bool = False,
    plan_validation_mode: bool = False,
    focused_claim_scope: dict[str, Any] | None = None,
    proof_closure_proposal_entity_id: str | None = None,
    proof_closure_proposal_claim_mode: str | None = None,
) -> tuple[list[dict[str, Any]], dict[str, str], dict[str, str], list[str], list[str]]:
    errors: list[str] = []
    warnings: list[str] = []
    runtime_statuses = _status(config)
    statuses = {} if plan_validation_mode else runtime_statuses
    lock = (
        None
        if plan_validation_mode
        else _claim_scope_plan_lock(focused_claim_scope)
        if focused_claim_scope is not None
        else _plan_lock(config)
    )
    validation_scope_entity_ids = (
        _locked_entity_closure(lock, focus_entity_id)
        if lock is not None and focus_entity_id is not None
        else None
    )
    locked_contracts = lock.get("entity_contracts") if isinstance(lock, dict) else None
    component_scope_ids: set[str] | None = None
    if validation_scope_entity_ids is not None and isinstance(locked_contracts, dict):
        component_scope_ids = set()
        for entity_id in validation_scope_entity_ids:
            contract = locked_contracts.get(entity_id)
            if not isinstance(contract, dict):
                raise ValidationError(f"frozen entity contract is missing: {entity_id}")
            component_ids = contract.get("semantic_component_closure_ids")
            if not isinstance(component_ids, list) or not all(
                isinstance(item, str) for item in component_ids
            ):
                raise ValidationError(
                    f"frozen entity contract lacks semantic component closure: {entity_id}; "
                    "refreeze with the current Proof Engine"
                )
            component_scope_ids.update(component_ids)
        statuses = {
            entity_id: row
            for entity_id, row in statuses.items()
            if entity_id in validation_scope_entity_ids
        }
    references = _registry(paths.references, "references")
    checks = _registry(paths.checks, "checks")
    by_name = {item.name: item for item in declarations}
    consumers_by_name: dict[str, set[str]] = {item.name: set() for item in declarations}
    for consumer_name, dependency_names in direct.items():
        for dependency_name in dependency_names:
            consumers_by_name.setdefault(dependency_name, set()).add(consumer_name)
    component_errors: list[str] = []
    try:
        components = _load_semantic_components(
            paths,
            config,
            declarations,
            references,
            direct,
            reachable_modules,
            component_scope_ids=component_scope_ids,
            component_errors=(
                component_errors if validation_scope_entity_ids is None else None
            ),
        )
    except (ValidationError, OSError, json.JSONDecodeError) as exc:
        components = {}
        errors.append(f"invalid Lean semantic component registry: {exc}")
    errors.extend(
        f"invalid Lean semantic component registry row: {message}"
        for message in component_errors
    )

    def semantic_component_closure(component_ids: list[str]) -> list[str]:
        closure: set[str] = set()
        queue = deque(component_ids)
        while queue:
            component_id = queue.popleft()
            if component_id in closure:
                continue
            component = components.get(component_id)
            if component is None:
                continue
            closure.add(component_id)
            queue.extend(component.get("dependency_component_ids", []))
        return sorted(closure)
    component_ids_by_declaration: dict[str, set[str]] = defaultdict(set)
    for component_id, component in components.items():
        declaration_name = component.get("declaration")
        if declaration_name is not None:
            # A declaration may simultaneously be a registered existing
            # semantic definition and the materialized output of its owning
            # Gate.  Both component identities describe the exact same Lean
            # boundary and must survive here; a one-to-one dict silently
            # discarded whichever registry row appeared first.
            component_ids_by_declaration[declaration_name].add(component_id)
    gate_names = {item.name for item in declarations if item.is_gate}
    all_manifests = (
        sorted(config.gate_units_root.rglob(config.gate_manifest_name))
        if config.gate_units_root.is_dir()
        else []
    )
    if validation_scope_entity_ids is not None and isinstance(locked_contracts, dict):
        manifests = []
        for entity_id in sorted(validation_scope_entity_ids):
            contract = locked_contracts[entity_id]
            relative = contract.get("manifest")
            if not isinstance(relative, str) or not relative:
                raise ValidationError(f"frozen entity contract lacks manifest: {entity_id}")
            manifests.append(resolve_inside(paths.root, relative))
    else:
        manifests = all_manifests
    if validation_scope_entity_ids is not None:
        selected = {path.resolve() for path in manifests}
        for ambient_manifest in all_manifests:
            if ambient_manifest.resolve() in selected:
                continue
            try:
                ambient_raw = load_json(ambient_manifest)
                if not isinstance(ambient_raw, dict):
                    continue
                for violation in _manifest_lifecycle_violations(ambient_raw):
                    warnings.append(
                        "AMBIENT Lean gate lifecycle violation outside the focused claim: "
                        f"{project_relative(paths.root, ambient_manifest)}: {violation}"
                    )
            except (ValidationError, OSError, json.JSONDecodeError):
                continue
    records: list[tuple[Path, dict[str, Any]]] = []
    entity_ids: set[str] = set()
    canonical_names: set[str] = set()
    for manifest in manifests:
        try:
            raw = load_json(manifest)
            if not isinstance(raw, dict) or raw.get("schema_version") != 3:
                raise ValidationError("schema_version must be 3")
            entity_id = _text(raw.get("entity_id"), "entity_id")
            canonical_name = _text(raw.get("canonical_name"), "canonical_name")
            if entity_id in entity_ids or canonical_name in canonical_names:
                raise ValidationError("entity_id and canonical_name must be unique")
            entity_ids.add(entity_id)
            canonical_names.add(canonical_name)
            records.append((manifest, raw))
        except (ValidationError, OSError, json.JSONDecodeError) as exc:
            errors.append(f"invalid Lean gate manifest {project_relative(paths.root, manifest)}: {exc}")

    target_components_by_entity: dict[str, list[str]] = {}
    planned_gate_by_entity: dict[str, str] = {}
    planned_entry_by_entity: dict[str, str] = {}
    planned_semantic_declarations_by_entity: dict[str, set[str]] = {}
    for _, raw in records:
        entity_id = raw["entity_id"].strip()
        lean_contract_raw = raw.get("lean_contract")
        if isinstance(lean_contract_raw, dict) and isinstance(
            lean_contract_raw.get("gate_declaration"), str
        ):
            planned_gate_by_entity[entity_id] = lean_contract_raw["gate_declaration"].strip()
        if isinstance(lean_contract_raw, dict) and isinstance(
            lean_contract_raw.get("entry_module"), str
        ):
            planned_entry_by_entity[entity_id] = lean_contract_raw["entry_module"].strip()
        raw_semantic_declarations = (
            lean_contract_raw.get("semantic_declarations", [])
            if isinstance(lean_contract_raw, dict)
            else []
        )
        planned_semantic_declarations_by_entity[entity_id] = {
            declaration.strip()
            for declaration in raw_semantic_declarations
            if isinstance(declaration, str) and declaration.strip()
        }
        profile = raw.get("mathematical_definition", {}).get("semantic_profile", {})
        component_map = profile.get("component_ids", {}) if isinstance(profile, dict) else {}
        values = (
            [component_map.get(field) for field in SEMANTIC_PROFILE_FIELDS]
            if isinstance(component_map, dict)
            else []
        )
        target_components_by_entity[entity_id] = sorted(
            {
                component_id
                for value in values
                for component_id in (
                    [value]
                    if isinstance(value, str) and value
                    else value
                    if isinstance(value, list)
                    else []
                )
                if isinstance(component_id, str) and component_id
            }
        )

    unit_dirs = [manifest.parent.resolve() for manifest, _ in records]
    unit_dir_set = set(unit_dirs)

    # Resolve source ownership once.  The old implementation performed a
    # Path.resolve/relative-to check for every (gate unit, source) pair.
    # Hierarchical proof DAGs may intentionally place child gate folders under
    # their parent gate folder.  Walking upward and stopping at the nearest
    # manifest directory gives every source exactly one owner while preserving
    # that useful on-disk hierarchy.
    modules_by_unit: dict[Path, list[str]] = defaultdict(list)
    gate_root = config.gate_units_root.resolve()
    for module, source in sources.items():
        source_path = (paths.root / source["path"]).resolve()
        try:
            source_path.relative_to(gate_root)
        except ValueError:
            continue
        ancestor = source_path.parent
        while ancestor != ancestor.parent:
            if ancestor in unit_dir_set:
                modules_by_unit[ancestor].append(module)
                break
            if ancestor == gate_root:
                break
            ancestor = ancestor.parent

    entities: list[dict[str, Any]] = []
    gate_to_entity: dict[str, str] = {}
    module_to_entity: dict[str, str] = {}
    semantic_fingerprints: dict[str, str] = {}
    validated_proof_closure_attestation_baseline_entity_ids: set[str] = set()
    for manifest, raw in records:
        entity_id = raw["entity_id"].strip()
        unit_dir = manifest.parent.resolve()
        relative_dir = project_relative(paths.root, unit_dir).replace("\\", "/")
        try:
            gate_kind = _text(raw.get("gate_kind"), "gate_kind")
            if gate_kind not in GATE_KINDS:
                raise ValidationError(
                    "gate_kind must be one of " + ", ".join(sorted(GATE_KINDS))
                )
            semantic_reference_id = _text(raw.get("semantic_reference_id"), "semantic_reference_id")
            if semantic_reference_id not in references:
                raise ValidationError(f"unknown semantic reference {semantic_reference_id}")
            _verify_reference(paths.root, semantic_reference_id, references[semantic_reference_id])
            definition = raw.get("mathematical_definition")
            if not isinstance(definition, dict):
                raise ValidationError("mathematical_definition must be an object")
            _text(definition.get("statement"), "mathematical_definition.statement")
            _text(definition.get("variables"), "mathematical_definition.variables")
            profile = definition.get("semantic_profile")
            if not isinstance(profile, dict):
                raise ValidationError("semantic_profile must be an object")
            for field in SEMANTIC_PROFILE_FIELDS:
                _text(profile.get(field), f"semantic_profile.{field}")
            component_map = profile.get("component_ids")
            if not isinstance(component_map, dict) or set(component_map) != set(
                SEMANTIC_PROFILE_FIELDS
            ):
                raise ValidationError(
                    "semantic_profile.component_ids must contain exactly object, scope, normalization"
                )
            target_component_ids: list[str] = []
            for field in SEMANTIC_PROFILE_FIELDS:
                field_component_ids = _profile_component_ids(
                    component_map.get(field),
                    label=f"semantic_profile.component_ids.{field}",
                    role=field,
                    components=components,
                )
                for component_id in field_component_ids:
                    if (
                        gate_kind != "expansion"
                        and components[component_id]["evidence_kind"]
                        == "reference-definition"
                    ):
                        raise ValidationError(
                            f"execution gate {entity_id} cannot use reference-only semantic component "
                            f"{component_id}; recursively expand until its exact Lean definition exists"
                        )
                target_component_ids.extend(field_component_ids)
            target_component_ids = sorted(set(target_component_ids))
            target_components_by_entity[entity_id] = target_component_ids
            fingerprint = _fingerprint(definition)
            if fingerprint in semantic_fingerprints:
                raise ValidationError(
                    f"semantic duplicate of {semantic_fingerprints[fingerprint]}; reuse the entity"
                )
            semantic_fingerprints[fingerprint] = entity_id

            lean_contract = raw.get("lean_contract")
            if not isinstance(lean_contract, dict):
                raise ValidationError("lean_contract must be an object")
            raw_semantic_declarations = lean_contract.get("semantic_declarations", [])
            if (
                not isinstance(raw_semantic_declarations, list)
                or not all(
                    isinstance(item, str) and item
                    for item in raw_semantic_declarations
                )
                or raw_semantic_declarations
                != sorted(set(raw_semantic_declarations))
            ):
                raise ValidationError(
                    "lean_contract.semantic_declarations must be a sorted unique string array"
                )
            semantic_declarations = list(raw_semantic_declarations)
            unit_sources = list(unit_dir.rglob("*.lean"))
            existing_producer: dict[str, Any] | None = None
            if gate_kind == "existing-producer":
                existing_check_path = unit_dir / "ExistingProducerCheck.lean"
                unexpected_sources = [
                    source
                    for source in unit_sources
                    if source.resolve() != existing_check_path.resolve()
                ]
                if unexpected_sources or len(unit_sources) > 1:
                    raise ValidationError(
                        "an existing-producer leaf cannot contain Lean source or a wrapper Entry; "
                        "only one exact ExistingProducerCheck.lean import/#check artifact is permitted"
                    )
                raw_existing = raw.get("existing_producer")
                if not isinstance(raw_existing, dict):
                    raise ValidationError("existing_producer must be an object")
                producer_name = _text(
                    raw_existing.get("declaration"), "existing_producer.declaration"
                )
                producer = by_name.get(producer_name)
                if producer is None:
                    raise ValidationError(f"unknown existing producer declaration: {producer_name}")
                external_source_path = raw_existing.get("external_source_path")
                external_module = raw_existing.get("external_module")
                external_olean_path = raw_existing.get("external_olean_path")
                external_fields = (
                    external_source_path,
                    external_module,
                    external_olean_path,
                )
                external_existing = any(value is not None for value in external_fields)
                if external_existing:
                    if not all(isinstance(value, str) and value.strip() for value in external_fields):
                        raise ValidationError(
                            "external existing producer requires external_source_path, "
                            "external_module, and external_olean_path"
                        )
                    resolved_external_source = resolve_inside(
                        paths.root, str(external_source_path)
                    )
                    resolved_external_olean = resolve_inside(
                        paths.root, str(external_olean_path)
                    )
                    if not resolved_external_source.is_file() or resolved_external_source.suffix != ".lean":
                        raise ValidationError("external existing producer source is missing")
                    if not resolved_external_olean.is_file() or resolved_external_olean.suffix != ".olean":
                        raise ValidationError("external existing producer canonical olean is missing")
                    if producer.path.replace("\\", "/") != project_relative(
                        paths.root, resolved_external_source
                    ).replace("\\", "/"):
                        raise ValidationError(
                            "external existing producer source does not match parsed declaration"
                        )
                    if producer.module != str(external_module).strip():
                        raise ValidationError(
                            "external existing producer module does not match parsed declaration"
                        )
                if producer.is_gate or producer.kind not in {"theorem", "lemma"}:
                    raise ValidationError(
                        "existing producer must be a premise-free theorem/lemma, not a Gate"
                    )
                if producer.module not in reachable_modules:
                    raise ValidationError("existing producer is not root-reachable")
                if unit_sources:
                    expected_check_source = (
                        f"import {producer.module}\n\n#check {producer_name}\n"
                    )
                    actual_check_source = unit_sources[0].read_text(encoding="utf-8")
                    if actual_check_source != expected_check_source:
                        raise ValidationError(
                            "ExistingProducerCheck.lean must contain exactly the producer module import "
                            "and one #check of the pinned existing producer declaration; declarations, "
                            "wrappers, extra commands, and alternate imports are forbidden"
                        )
                expected_producer_sha = _text(
                    raw_existing.get("declaration_sha256"),
                    "existing_producer.declaration_sha256",
                ).lower()
                actual_producer_sha = sha256_bytes(producer.text.encode("utf-8"))
                if expected_producer_sha != actual_producer_sha:
                    raise ValidationError("existing producer declaration hash drifted")
                producer_check_id = _text(
                    raw_existing.get("check_id"), "existing_producer.check_id"
                )
                if producer_check_id not in checks or checks[producer_check_id].get("kind") != "formalization":
                    raise ValidationError(
                        "existing producer must pin a registered formalization check"
                    )
                if external_existing:
                    check_inputs = checks[producer_check_id].get("inputs")
                    pinned_paths = {
                        str(item.get("path", "")).replace("\\", "/")
                        for item in check_inputs
                        if isinstance(item, dict)
                    } if isinstance(check_inputs, list) else set()
                    required_external_paths = {
                        project_relative(paths.root, resolved_external_source).replace("\\", "/"),
                        project_relative(paths.root, resolved_external_olean).replace("\\", "/"),
                    }
                    if not required_external_paths <= pinned_paths:
                        raise ValidationError(
                            "external existing producer formalization check must pin its exact "
                            "source and canonical olean"
                        )
                if set(lean_contract) != {"existing_producer_declaration"}:
                    raise ValidationError(
                        "existing-producer lean_contract must contain only existing_producer_declaration"
                    )
                if lean_contract.get("existing_producer_declaration") != producer_name:
                    raise ValidationError("lean_contract existing producer declaration mismatch")
                entry_module = producer.module
                entry_path = paths.root / producer.path
                gate_declaration = producer_name
                planned_close = producer_name
                existing_producer = {
                    "declaration": producer_name,
                    "declaration_sha256": expected_producer_sha,
                    "check_id": producer_check_id,
                    "source": {
                        "path": producer.path.replace("\\", "/"),
                        "line": producer.line,
                        "kind": producer.kind,
                    },
                }
                if external_existing:
                    existing_producer.update(
                        {
                            "external_source_path": project_relative(
                                paths.root, resolved_external_source
                            ).replace("\\", "/"),
                            "external_module": producer.module,
                            "external_olean_path": project_relative(
                                paths.root, resolved_external_olean
                            ).replace("\\", "/"),
                        }
                    )
                for component_id in target_component_ids:
                    component = components[component_id]
                    if (
                        component["evidence_kind"] in GATE_OUTPUT_EVIDENCE_KINDS
                        and component.get("producer_entity_id") == entity_id
                        and component.get("planned_declaration") == producer_name
                        and component.get("materialized") is True
                        and component.get("materialization_kind") == "close-theorem"
                    ):
                        # The existing theorem itself is this leaf's exact
                        # output.  It has no local Gate/recipe and must not be
                        # rewritten as a dummy semantic definition.
                        continue
                    if component["evidence_kind"] != "lean-definition":
                        raise ValidationError(
                            "existing producer can expose only materialized Lean semantic "
                            "components or its own exact theorem output"
                        )
                    semantic_declaration = by_name[component["declaration"]]
                    if not _signature_transparently_mentions(
                        producer,
                        semantic_declaration,
                        direct=direct,
                        declarations_by_name=by_name,
                    ):
                        raise ValidationError(
                            f"existing producer signature does not bind semantic component {component_id}"
                        )
            else:
                if "existing_producer" in raw:
                    raise ValidationError(
                        "existing_producer metadata is allowed only for existing-producer leaves"
                    )
                entry_module = _text(
                    lean_contract.get("entry_module"), "lean_contract.entry_module"
                )
                entry_path = config.lean_root.joinpath(*entry_module.split(".")).with_suffix(".lean")
                if unit_sources and not entry_path.is_file():
                    raise ValidationError(
                        "lean_contract.entry_module does not resolve to an existing Lean source; "
                        "the gate folder name must match the importable Lean module path: "
                        + project_relative(paths.root, entry_path).replace("\\", "/")
                    )
                if entry_path.is_file() and not _inside(entry_path, unit_dir):
                    raise ValidationError(
                        "lean_contract.entry_module resolves outside its gate folder: "
                        + project_relative(paths.root, entry_path).replace("\\", "/")
                    )
                gate_declaration = _text(
                    lean_contract.get("gate_declaration"), "lean_contract.gate_declaration"
                )
                planned_close = _text(
                    lean_contract.get("close_declaration"), "lean_contract.close_declaration"
                )

            sealed_kernel_dependency = _is_current_sealed_kernel_dependency(
                paths,
                config,
                statuses=runtime_statuses,
                entity_id=entity_id,
                focus_entity_id=focus_entity_id,
                manifest=manifest,
                unit_dir=unit_dir,
                entry_module=entry_module,
                planned_close=planned_close,
                semantic_fingerprint=fingerprint,
            )

            dependency_rows = raw.get("dependencies")
            if not isinstance(dependency_rows, list):
                raise ValidationError("dependencies must be an array")
            dependencies: list[str] = []
            for number, dependency in enumerate(dependency_rows):
                if not isinstance(dependency, dict):
                    raise ValidationError(f"dependency {number} must be an object")
                dependency_id = _text(dependency.get("entity_id"), f"dependency {number}.entity_id")
                _text(dependency.get("role"), f"dependency {number}.role")
                reference_id = _text(
                    dependency.get("reference_id"), f"dependency {number}.reference_id"
                )
                if reference_id not in references:
                    raise ValidationError(f"unknown dependency reference {reference_id}")
                _verify_reference(paths.root, reference_id, references[reference_id])
                dependencies.append(dependency_id)
            if dependencies != sorted(set(dependencies)):
                raise ValidationError("dependencies must be sorted and unique by entity_id")
            if gate_kind == "composite" and not dependencies:
                raise ValidationError("a composite gate must depend on at least one semantic sub-gate")
            if gate_kind == "existing-producer" and dependencies:
                raise ValidationError("an existing-producer semantic leaf cannot have child gates")
            allowed_component_producers = {entity_id, *dependencies}
            invalid_planned_outputs = sorted(
                component_id
                for component_id in target_component_ids
                if components[component_id]["evidence_kind"] in GATE_OUTPUT_EVIDENCE_KINDS
                and components[component_id]["producer_entity_id"]
                not in allowed_component_producers
            )
            if invalid_planned_outputs:
                raise ValidationError(
                    "gate target uses planned outputs from unrelated entities: "
                    + ", ".join(invalid_planned_outputs)
                )

            basis_rows = raw.get("assembly_basis")
            if not isinstance(basis_rows, list):
                raise ValidationError("assembly_basis must be an array")
            proof_contract_raw = raw.get("proof_contract")
            foundation_declarations_raw = (
                proof_contract_raw.get("foundation_declarations", [])
                if isinstance(proof_contract_raw, dict)
                else []
            )
            if (
                not isinstance(foundation_declarations_raw, list)
                or foundation_declarations_raw != sorted(set(foundation_declarations_raw))
                or not all(
                    isinstance(name, str)
                    and FOUNDATION_DECLARATION_NAME_RE.fullmatch(name)
                    for name in foundation_declarations_raw
                )
            ):
                raise ValidationError(
                    "proof_contract.foundation_declarations must be a sorted unique array of Lean names"
                )
            explicit_foundation_declarations = list(foundation_declarations_raw)
            local_foundations = sorted(
                name for name in explicit_foundation_declarations if name in by_name
            )
            if local_foundations:
                raise ValidationError(
                    "project declarations cannot be hidden as external foundations; use "
                    "assembly_basis or dependencies: " + ", ".join(local_foundations)
                )
            if (
                gate_kind == "atomic"
                and not basis_rows
                and not dependencies
                and not explicit_foundation_declarations
                and not _allow_proof_closure_empty_basis_bootstrap(
                    proposal_claim_mode=proof_closure_proposal_claim_mode,
                    proposal_entity_id=proof_closure_proposal_entity_id,
                    focus_entity_id=focus_entity_id,
                    manifest_entity_id=entity_id,
                    gate_kind=gate_kind,
                    dependencies=dependencies,
                    assembly_basis=basis_rows,
                    foundation_declarations=explicit_foundation_declarations,
                )
            ):
                raise ValidationError(
                    "an atomic dependency leaf must bind assembly_basis or explicit external foundations"
                )
            if gate_kind == "expansion" and basis_rows:
                raise ValidationError("an expansion gate cannot claim an assembly basis")
            if gate_kind == "existing-producer" and basis_rows:
                raise ValidationError(
                    "an existing-producer leaf binds the original theorem directly, not as assembly_basis"
                )
            basis: list[dict[str, Any]] = []
            component_by_declaration = {
                item["declaration"]: component_id
                for component_id, item in components.items()
                if item["evidence_kind"] == "lean-definition"
            }
            planned_child_gate_declarations = {
                planned_gate_by_entity[dependency_id]
                for dependency_id in dependencies
                if dependency_id in planned_gate_by_entity
            }
            planned_child_semantic_declarations = {
                declaration
                for dependency_id in dependencies
                for declaration in planned_semantic_declarations_by_entity.get(
                    dependency_id, set()
                )
            }
            planned_child_entry_modules = {
                planned_entry_by_entity[dependency_id]
                for dependency_id in dependencies
                if dependency_id in planned_entry_by_entity
            }
            planned_child_gate_contracts = [
                (planned_gate_by_entity[dependency_id], planned_entry_by_entity[dependency_id])
                for dependency_id in dependencies
                if dependency_id in planned_gate_by_entity
                and dependency_id in planned_entry_by_entity
            ]
            for number, row in enumerate(basis_rows):
                if not isinstance(row, dict):
                    raise ValidationError(f"assembly_basis {number} must be an object")
                declaration_name = _text(row.get("declaration"), f"assembly_basis {number}.declaration")
                role = _text(row.get("role"), f"assembly_basis {number}.role")
                check_id = row.get("check_id")
                declaration = by_name.get(declaration_name)
                declaration_sha256 = row.get("declaration_sha256")
                component_ids = _component_ids(
                    row.get("component_ids"),
                    label=f"assembly_basis {number}.component_ids",
                    components=components,
                    allow_empty=True,
                )
                if (
                    declaration is not None
                    and declaration.is_gate
                    and not _is_explicit_proof_only_prop_structure_basis(
                        declaration,
                        gate_declaration_name=gate_declaration,
                        entry_module=entry_module,
                        component_ids=component_ids,
                        check_id=check_id,
                        direct=direct,
                        declarations_by_name=by_name,
                    )
                ):
                    raise ValidationError(f"basis {declaration_name} is a gate; use dependencies")
                if declaration is None and (not isinstance(check_id, str) or check_id not in checks):
                    raise ValidationError(
                        f"external basis {declaration_name} must bind a known formalization check"
                    )
                if (
                    declaration is not None
                    and declaration.module not in reachable_modules
                    and declaration.module not in planned_child_entry_modules
                ):
                    raise ValidationError(f"basis is not root-reachable: {declaration_name}")
                if check_id is not None:
                    if not isinstance(check_id, str) or check_id not in checks:
                        raise ValidationError(f"unknown assembly basis check {check_id}")
                    if checks[check_id].get("kind") != "formalization":
                        raise ValidationError(f"basis check is not formalization: {check_id}")
                if sealed_kernel_dependency:
                    expected_declaration_sha256 = (
                        declaration_sha256.lower()
                        if isinstance(declaration_sha256, str)
                        else None
                    )
                    source = (
                        {
                            "path": declaration.path.replace("\\", "/"),
                            "line": declaration.line,
                            "kind": declaration.kind,
                        }
                        if declaration is not None
                        else None
                    )
                    basis.append(
                        {
                            "declaration": declaration_name,
                            "role": role,
                            "check_id": check_id,
                            "declaration_sha256": expected_declaration_sha256,
                            "source": source,
                            "component_ids": component_ids,
                            "signature_component_ids": component_ids,
                            "signature_child_gates": [],
                            "signature_foundation_declarations": [],
                        }
                    )
                    continue
                reference_only = [
                    component_id
                    for component_id in component_ids
                    if components[component_id]["evidence_kind"] != "lean-definition"
                ]
                if reference_only:
                    raise ValidationError(
                        f"assembly basis {declaration_name} cannot claim reference-only components: "
                        + ", ".join(reference_only)
                    )
                if declaration is not None:
                    expected_declaration_sha256 = _text(
                        declaration_sha256,
                        f"assembly_basis {number}.declaration_sha256",
                    ).lower()
                    actual_declaration_sha256 = sha256_bytes(
                        declaration.text.encode("utf-8")
                    )
                    if expected_declaration_sha256 != actual_declaration_sha256:
                        raise ValidationError(
                            f"assembly basis declaration drifted: {declaration_name}"
                        )
                    source = {
                        "path": declaration.path.replace("\\", "/"),
                        "line": declaration.line,
                        "kind": declaration.kind,
                    }
                    semantic_signature_dependencies = _public_signature_dependencies(
                        declaration,
                        direct=direct,
                        declarations_by_name=by_name,
                    )
                    uncovered_components = []
                    for component_id in component_ids:
                        semantic_declaration = by_name[
                            components[component_id]["declaration"]
                        ]
                        if (
                            not _signature_mentions(
                                declaration, semantic_declaration, direct=direct
                            )
                            and semantic_declaration.name
                            not in semantic_signature_dependencies
                        ):
                            uncovered_components.append(component_id)
                    if uncovered_components:
                        raise ValidationError(
                            f"assembly basis {declaration_name} signature does not bind claimed "
                            "semantic components: " + ", ".join(uncovered_components)
                        )
                    bound_component_ids: list[str] = []
                    bound_child_gates: list[str] = []
                    row_foundation_declarations: list[str] = []
                    hidden_semantic_dependencies: list[str] = []
                    for dependency_name in semantic_signature_dependencies:
                        dependency_component_id = component_by_declaration.get(dependency_name)
                        if dependency_component_id is not None:
                            if dependency_component_id not in component_ids:
                                hidden_semantic_dependencies.append(
                                    f"{dependency_name} (component {dependency_component_id} not claimed)"
                                )
                            else:
                                bound_component_ids.append(dependency_component_id)
                            continue
                        if dependency_name in planned_child_gate_declarations:
                            bound_child_gates.append(dependency_name)
                            continue
                        if dependency_name in planned_child_semantic_declarations:
                            # A direct child Gate may export reusable local
                            # definitions in addition to its close theorem.
                            # Treat those exact declared outputs as dependency
                            # evidence; their producer still has to clear the
                            # ordinary kernel-only dependency frontier.
                            bound_child_gates.append(dependency_name)
                            continue
                        dependency_declaration = by_name[dependency_name]
                        result_child_gates = _prop_structure_result_child_gates(
                            declaration,
                            dependency_declaration,
                            component_ids=component_ids,
                            check_id=check_id,
                            child_gate_contracts=planned_child_gate_contracts,
                            direct=direct,
                            declarations_by_name=by_name,
                        )
                        if result_child_gates:
                            # This exact hash-pinned basis method constructs a
                            # Prop-valued evidence object immediately consumed
                            # as a premise of a planned child Gate.
                            bound_child_gates.extend(result_child_gates)
                            continue
                        if re.match(r"\s*private\b", dependency_declaration.text):
                            hidden_semantic_dependencies.append(
                                f"{dependency_name} (private declaration cannot be an "
                                "external recipe foundation)"
                            )
                            continue
                        independent_consumers = {
                            consumer_name
                            for consumer_name in consumers_by_name.get(dependency_name, set())
                            - {declaration.name, gate_declaration, planned_close, dependency_name}
                            if not _is_parser_generated_structure_projection(
                                consumer_name,
                                dependency_name,
                                direct=direct,
                                declarations_by_name=by_name,
                            )
                        }
                        if (
                            not dependency_declaration.is_gate
                            and dependency_declaration.module in reachable_modules
                            and independent_consumers
                            and not dependency_declaration.path.replace("\\", "/").startswith(
                                project_relative(paths.root, config.gate_units_root).replace(
                                    "\\", "/"
                                )
                                + "/"
                            )
                        ):
                            row_foundation_declarations.append(dependency_name)
                            continue
                        hidden_semantic_dependencies.append(dependency_name)
                    if hidden_semantic_dependencies:
                        raise ValidationError(
                            f"assembly basis {declaration_name} signature hides semantic "
                            "dependencies that are neither claimed components, planned child "
                            "gates, nor independently consumed root-reachable foundations: "
                            + ", ".join(hidden_semantic_dependencies)
                        )
                else:
                    if declaration_sha256 is not None:
                        raise ValidationError(
                            f"external assembly basis cannot pin a local declaration hash: {declaration_name}"
                        )
                    if component_ids:
                        raise ValidationError(
                            f"external assembly basis cannot claim unchecked local semantic components: "
                            f"{declaration_name}"
                        )
                    expected_declaration_sha256 = None
                    source = None
                    bound_component_ids = []
                    bound_child_gates = []
                    row_foundation_declarations = []
                basis.append(
                    {
                        "declaration": declaration_name,
                        "role": role,
                        "check_id": check_id,
                        "declaration_sha256": expected_declaration_sha256,
                        "source": source,
                        "component_ids": component_ids,
                        "signature_component_ids": sorted(set(bound_component_ids)),
                        "signature_child_gates": sorted(set(bound_child_gates)),
                        "signature_foundation_declarations": sorted(
                            set(row_foundation_declarations)
                        ),
                    }
                )

            # Recipe foundations are an entity-level contract.  Each basis row
            # independently contributes the foundations that occur in its
            # signature, so the available set must not depend on which row
            # happens to be last in the manifest.
            recipe_foundation_declarations = _recipe_foundation_declarations(
                explicit_foundation_declarations,
                basis,
            )

            attestation_manifest = raw
            focused_contract = (
                locked_contracts.get(entity_id)
                if isinstance(locked_contracts, dict)
                else None
            )
            focused_build_baseline = (
                focused_contract.get("_focused_placeholder_build_baseline")
                if isinstance(focused_contract, dict)
                else None
            )
            focused_proof_closure_attestation = (
                focused_contract.get(
                    "_focused_proof_closure_attestation_baseline"
                )
                if isinstance(focused_contract, dict)
                else None
            )
            if focused_proof_closure_attestation is not None:
                baseline_manifest = (
                    focused_proof_closure_attestation.get("manifest")
                    if isinstance(focused_proof_closure_attestation, dict)
                    else None
                )
                if (
                    proof_closure_proposal_claim_mode != "correction"
                    or proof_closure_proposal_entity_id != entity_id
                    or focus_entity_id != entity_id
                    or not isinstance(baseline_manifest, dict)
                    or focused_proof_closure_attestation.get("entity_id")
                    != entity_id
                    or focused_proof_closure_attestation.get(
                        "current_manifest_sha256"
                    )
                    != sha256_file(unit_dir / config.gate_manifest_name)
                ):
                    raise ValidationError(
                        "focused proof-closure attestation baseline is malformed"
                    )
                validated_proof_closure_attestation_baseline_entity_ids.add(
                    entity_id
                )
                attestation_manifest = baseline_manifest
            if isinstance(focused_build_baseline, dict) and isinstance(
                focused_build_baseline.get("build"), dict
            ):
                if focused_proof_closure_attestation is not None:
                    raise ValidationError(
                        "focused proof-closure attestation baseline conflicts with "
                        "placeholder build materialization"
                    )
                attestation_manifest = {
                    **raw,
                    "build": focused_build_baseline["build"],
                }
            try:
                atomicity_attestation = _validate_atomicity_attestation(
                    raw.get("adversarial_atomicity_attestation"),
                    manifest=attestation_manifest,
                    gate_kind=gate_kind,
                )
            except ValidationError:
                atomicity_attestation = None
            legacy_string_side_conditions_reviewed = bool(
                isinstance(atomicity_attestation, dict)
                and atomicity_attestation.get("claims", {}).get(
                    "all_side_conditions_bound"
                )
                is True
            )

            proof_contract = raw.get("proof_contract")
            if not isinstance(proof_contract, dict):
                raise ValidationError("proof_contract must be an object")
            _text(proof_contract.get("paper_route"), "proof_contract.paper_route")
            _text(proof_contract.get("acceptance"), "proof_contract.acceptance")
            decomposition_complete = proof_contract.get("decomposition_complete")
            if gate_kind == "expansion":
                if decomposition_complete is not False:
                    raise ValidationError(
                        "an expansion gate must set proof_contract.decomposition_complete to false"
                    )
                if proof_contract.get("recipe") not in (None, []):
                    raise ValidationError(
                        "an expansion gate cannot contain a proof recipe"
                    )
                recipe = []
                expansion_contract = _validate_expansion_contract(
                    raw.get("expansion_contract"),
                    references=references,
                    root=paths.root,
                )
            elif gate_kind == "existing-producer":
                if decomposition_complete is not True:
                    raise ValidationError(
                        "an existing-producer leaf must have a complete semantic decomposition"
                    )
                if proof_contract.get("recipe") not in (None, []):
                    raise ValidationError(
                        "an existing-producer leaf cannot contain a wrapper proof recipe"
                    )
                recipe = []
                expansion_contract = None
            else:
                if decomposition_complete is not True:
                    raise ValidationError(
                        "atomic and composite gates must have a complete decomposition"
                    )
                if sealed_kernel_dependency:
                    recipe = proof_contract.get("recipe")
                    if not isinstance(recipe, list):
                        raise ValidationError("sealed kernel dependency recipe must be an array")
                else:
                    recipe = _validate_recipe(
                        proof_contract.get("recipe"),
                        entity_id=entity_id,
                        dependencies=dependencies,
                        dependency_components=target_components_by_entity,
                        basis=basis,
                        foundation_declarations=recipe_foundation_declarations,
                        components=components,
                        declarations_by_name=by_name,
                        target_component_ids=target_component_ids,
                        references=references,
                        planned_close=planned_close,
                        gate_declaration=gate_declaration,
                        root=paths.root,
                        structured=True,
                        legacy_string_side_conditions_reviewed=(
                            legacy_string_side_conditions_reviewed
                        ),
                        gate_kind=gate_kind,
                        focus_entity_id=focus_entity_id,
                        proof_closure_proposal_entity_id=(
                            proof_closure_proposal_entity_id
                        ),
                        proof_closure_proposal_claim_mode=(
                            proof_closure_proposal_claim_mode
                        ),
                    )
                # A composite may construct an already named paper Gate
                # structure.  Such a declaration is a mathematical target,
                # not an admissible premise: it must be registered with the
                # dedicated ``target`` role, occur directly in this entity's
                # Gate interface, and be the exact output type of the recipe.
                # The ordinary assembly-basis check above continues to reject
                # every Gate declaration, including this one.
                recipe_output_types = {
                    step["output_type"] for step in recipe if step["output_type"] is not None
                }
                direct_gate_dependencies = set(direct.get(gate_declaration, set()))
                child_gate_declarations = {
                    planned_gate_by_entity[dependency_id]
                    for dependency_id in dependencies
                    if dependency_id in planned_gate_by_entity
                }
                for component_id in target_component_ids:
                    component = components[component_id]
                    component_declaration = component.get("declaration")
                    declaration = by_name.get(component_declaration)
                    if declaration is None or not declaration.is_gate:
                        continue
                    if "target" not in component["roles"]:
                        raise ValidationError(
                            f"semantic Gate component {component_id} must carry the target role"
                        )
                    # A producer may register its own literal Gate definition as
                    # the semantic interface contract.  In that case the Gate is
                    # the recipe output type itself, rather than a declaration
                    # referenced by the Gate body.  Keep this case narrow: the
                    # component must explicitly carry the complete interface
                    # roles, and the recipe must construct the identical Gate.
                    if component_declaration == gate_declaration:
                        required_interface_roles = {"normalization", "scope", "target"}
                        if not required_interface_roles.issubset(set(component["roles"])):
                            raise ValidationError(
                                f"self semantic Gate component {component_id} must carry "
                                "normalization, scope, and target roles"
                            )
                        if component_declaration not in recipe_output_types:
                            raise ValidationError(
                                f"self semantic Gate component {component_declaration} is not "
                                "constructed by the proof recipe"
                            )
                        continue
                    if component_declaration not in direct_gate_dependencies:
                        raise ValidationError(
                            f"semantic Gate target {component_declaration} is not a direct target "
                            f"of {gate_declaration}"
                        )
                    if component_declaration not in recipe_output_types:
                        raise ValidationError(
                            f"semantic Gate target {component_declaration} is not constructed by "
                            "the proof recipe"
                        )
                    if component_declaration in child_gate_declarations:
                        raise ValidationError(
                            f"semantic Gate target {component_declaration} is also a child premise"
                        )
                expansion_contract = None
            if semantic_declarations:
                declared_recipe_outputs = {
                    components[component_id].get("planned_declaration")
                    for step in recipe
                    for component_id in step["output_component_ids"]
                    if component_id in components
                    and components[component_id].get("evidence_kind")
                    in GATE_OUTPUT_EVIDENCE_KINDS
                    and components[component_id].get("producer_entity_id")
                    == entity_id
                }
                producer_local_semantic_declarations: set[str] = set()
                if _recipe_declares_own_close_output(
                    planned_close, declared_recipe_outputs
                ):
                    for semantic_declaration in semantic_declarations:
                        declaration = by_name.get(semantic_declaration)
                        if (
                            declaration is None
                            or declaration.is_gate
                            or declaration.kind
                            not in SEMANTIC_COMPONENT_DECLARATION_KINDS
                        ):
                            continue
                        declaration_path = resolve_inside(
                            paths.root, declaration.path, must_exist=True
                        )
                        if declaration_path.parent == unit_dir:
                            producer_local_semantic_declarations.add(
                                semantic_declaration
                            )
                missing_semantic_declarations = sorted(
                    set(semantic_declarations)
                    - declared_recipe_outputs
                    - producer_local_semantic_declarations
                )
                if missing_semantic_declarations:
                    raise ValidationError(
                        "lean_contract.semantic_declarations are not self-produced recipe outputs: "
                        + ", ".join(missing_semantic_declarations)
                    )
            max_helpers = int(proof_contract.get("max_local_declarations", 24))
            max_lines = int(proof_contract.get("max_source_lines", 2000))
            if gate_kind == "existing-producer":
                if max_helpers != 0 or max_lines != 0:
                    raise ValidationError(
                        "existing-producer proof scope budgets must both be zero"
                    )
            elif max_helpers < 1 or max_lines < 1:
                raise ValidationError("proof scope budgets must be positive")

            build = raw.get("build")
            if not isinstance(build, dict):
                raise ValidationError("build must be an object")
            build_cwd = resolve_inside(paths.root, _text(build.get("cwd"), "build.cwd"), must_exist=True)
            if not build_cwd.is_dir():
                raise ValidationError("build.cwd must be a directory")
            command = build.get("command")
            if not isinstance(command, list) or not command or not all(
                isinstance(part, str) and part for part in command
            ):
                raise ValidationError("build.command must be a nonempty string array")
            timeout = int(build.get("timeout_seconds", 3600))
            if timeout < 1:
                raise ValidationError("build.timeout_seconds must be positive")

            unit_modules = sorted(modules_by_unit.get(unit_dir, []))
            if gate_kind == "expansion" and unit_modules:
                raise ValidationError(
                    "an expansion gate folder may contain only its manifest, not Lean sources"
                )
            exact_target_artifact = None
            if gate_kind in {"atomic", "composite"} and not unit_modules:
                exact_target_artifact = _exact_target_signature_artifact(
                    unit_dir, gate_declaration
                )
                if exact_target_artifact is None:
                    raise ValidationError(
                        "an unmaterialized atomic or composite gate requires WORKCARD.md with a fenced "
                        "exact Lean Gate declaration; a natural-language statement cannot "
                        "support exact_target_signature_resolved"
                    )
                exact_target_artifact["path"] = project_relative(
                    paths.root, unit_dir / "WORKCARD.md"
                ).replace("\\", "/")
            for module in unit_modules:
                if module in module_to_entity:
                    raise ValidationError(f"module belongs to two gate folders: {module}")
                module_to_entity[module] = entity_id
            gate_to_entity[gate_declaration] = entity_id
            row_status = statuses.get(entity_id, {"state": "open"})
            if row_status["state"] == "kernel-only":
                missing_outputs = sorted(
                    component_id
                    for component_id in target_component_ids
                    if components[component_id]["evidence_kind"]
                    in GATE_OUTPUT_EVIDENCE_KINDS
                    and components[component_id]["producer_entity_id"] == entity_id
                    and not components[component_id]["materialized"]
                )
                if missing_outputs:
                    raise ValidationError(
                        "kernel-only gate has unmaterialized semantic outputs: "
                        + ", ".join(missing_outputs)
                    )
            contract_component_ids = set(target_component_ids)
            for basis_row in basis:
                contract_component_ids.update(basis_row["component_ids"])
            for recipe_step in recipe:
                contract_component_ids.update(recipe_step["output_component_ids"])

            entities.append(
                {
                    "entity_id": entity_id,
                    "canonical_name": raw["canonical_name"].strip(),
                    "gate_kind": gate_kind,
                    "folder": relative_dir,
                    "manifest": project_relative(paths.root, manifest).replace("\\", "/"),
                    "manifest_sha256": sha256_file(manifest),
                    "semantic_reference_id": semantic_reference_id,
                    "semantic_fingerprint": fingerprint,
                    "gate_declaration": gate_declaration,
                    "planned_close_declaration": planned_close,
                    "semantic_declarations": semantic_declarations,
                    "foundation_declarations": recipe_foundation_declarations,
                    "entry_module": entry_module,
                    "depends_on": dependencies,
                    "dependencies": dependency_rows,
                    "assembly_basis": basis,
                    "proof_contract": proof_contract,
                    "proof_recipe": recipe,
                    "expansion_contract": expansion_contract,
                    "adversarial_atomicity_attestation": atomicity_attestation,
                    "max_local_declarations": max_helpers,
                    "max_source_lines": max_lines,
                    "state": row_status["state"],
                    "close_declaration": row_status.get("close_declaration"),
                    "modules": unit_modules,
                    "exact_target_signature_artifact": exact_target_artifact,
                    "build": {
                        "cwd": project_relative(paths.root, build_cwd).replace("\\", "/"),
                        "command": command,
                        "timeout_seconds": timeout,
                    },
                    "mathematical_definition": definition,
                    "existing_producer": existing_producer,
                    "semantic_component_ids": target_component_ids,
                    "semantic_component_closure_ids": semantic_component_closure(
                        sorted(contract_component_ids)
                    ),
                    "semantic_components": [
                        components[component_id] for component_id in target_component_ids
                    ],
                    "sealed_kernel_dependency": sealed_kernel_dependency,
                }
            )
        except (ValidationError, OSError, json.JSONDecodeError, ValueError) as exc:
            errors.append(f"Lean gate entity {entity_id} ({relative_dir}): {exc}")

    entity_index = {item["entity_id"]: item for item in entities}
    unknown_status = sorted(set(statuses) - set(entity_index))
    if unknown_status:
        errors.append("Lean entity status references unknown entities: " + ", ".join(unknown_status))
    for entity in entities:
        missing = sorted(set(entity["depends_on"]) - set(entity_index))
        if missing:
            errors.append(f"entity {entity['entity_id']} has unknown dependencies: {', '.join(missing)}")

    colours = {entity_id: 0 for entity_id in entity_index}
    def visit(entity_id: str) -> None:
        colours[entity_id] = 1
        for dependency in entity_index[entity_id]["depends_on"]:
            if dependency not in colours:
                continue
            if colours[dependency] == 1:
                errors.append(f"Lean semantic dependency cycle through {dependency}")
            elif colours[dependency] == 0:
                visit(dependency)
        colours[entity_id] = 2
    for entity_id in sorted(entity_index):
        if colours[entity_id] == 0:
            visit(entity_id)

    for component_id, component in components.items():
        if component["evidence_kind"] not in GATE_OUTPUT_EVIDENCE_KINDS:
            continue
        producer_entity_id = component["producer_entity_id"]
        producer = entity_index.get(producer_entity_id)
        if producer is None:
            errors.append(
                f"planned semantic output {component_id} names unknown producer "
                f"{producer_entity_id}"
            )
        elif component_id not in producer["semantic_component_ids"]:
            errors.append(
                f"planned semantic output {component_id} is not exposed by producer "
                f"{producer_entity_id}"
            )
        elif component.get("materialization_kind") == "close-theorem":
            close_declaration = producer["planned_close_declaration"]
            if component.get("planned_declaration") != close_declaration:
                errors.append(
                    f"planned semantic output {component_id} materialized as theorem "
                    f"{component.get('planned_declaration')}, but producer {producer_entity_id} "
                    f"closes with {close_declaration}"
                )
            elif (
                producer["gate_kind"] != "existing-producer"
                and producer["gate_declaration"] not in direct.get(close_declaration, set())
                and not _close_literally_states_gate_body(
                    by_name.get(producer["gate_declaration"]),
                    by_name.get(close_declaration),
                )
            ):
                errors.append(
                    f"planned semantic output {component_id} close theorem "
                    f"{close_declaration} does not prove producer gate "
                    f"{producer['gate_declaration']}"
                )

    component_consumers: dict[str, list[str]] = {
        component_id: [] for component_id in components
    }
    for component_id, component in components.items():
        for dependency_component_id in component.get("dependency_component_ids", []):
            component_consumers[dependency_component_id].append(
                f"component:{component_id}"
            )
    for entity in entities:
        for component_id in entity["semantic_component_ids"]:
            component_consumers[component_id].append(
                f"entity-interface:{entity['entity_id']}"
            )
        for basis_row in entity["assembly_basis"]:
            for component_id in basis_row["component_ids"]:
                component_consumers[component_id].append(
                    f"entity-basis:{entity['entity_id']}:{basis_row['declaration']}"
                )
    orphan_components = sorted(
        component_id
        for component_id, consumers in component_consumers.items()
        if not consumers
    )
    if orphan_components:
        errors.append(
            "semantic components have no component or gate consumer: "
            + ", ".join(orphan_components)
        )

    declarations_by_module: dict[str, list[Any]] = defaultdict(list)
    modules_by_path: dict[str, set[str]] = defaultdict(set)
    owned_declaration_names_by_entity: dict[str, set[str]] = defaultdict(set)
    for declaration in declarations:
        declarations_by_module[declaration.module].append(declaration)
        modules_by_path[declaration.path.replace("\\", "/")].add(
            declaration.module
        )
        owner = module_to_entity.get(declaration.module)
        if owner is not None:
            owned_declaration_names_by_entity[owner].add(declaration.name)
    all_owned_declaration_names = set().union(
        *owned_declaration_names_by_entity.values()
    ) if owned_declaration_names_by_entity else set()
    existing_producer_boundaries_all = {
        item["gate_declaration"]
        for item in entities
        if item["gate_kind"] == "existing-producer"
    }

    # Build one project-wide inverted signature index per scan.  Workcards can
    # then surface a small, ranked set of existing theorem/definition evidence
    # without making every worker grep or reparse the repository independently.
    # This is advisory reuse discovery only: a candidate earns no semantic
    # credit until a reviewer explicitly binds it as basis or a child gate.
    signature_token_index: dict[str, set[str]] = defaultdict(set)
    for declaration in declarations:
        if declaration.kind == "axiom":
            continue
        for token in set(
            DECLARATION_SIGNATURE_TOKEN_RE.findall(
                _declaration_signature_text(declaration)
            )
        ):
            signature_token_index[token].add(declaration.name)
    basis_consumers_by_declaration: dict[str, set[str]] = defaultdict(set)
    for candidate_entity in entities:
        for basis_row in candidate_entity["assembly_basis"]:
            basis_consumers_by_declaration[basis_row["declaration"]].add(
                candidate_entity["entity_id"]
            )
    for entity in entities:
        matched_components_by_declaration: dict[str, set[str]] = defaultdict(set)
        for component_id in entity["semantic_component_closure_ids"]:
            component = components.get(component_id)
            if component is None or not isinstance(
                component.get("declaration"), str
            ):
                continue
            semantic_name = component["declaration"]
            for token in {semantic_name, semantic_name.rsplit(".", 1)[-1]}:
                for declaration_name in signature_token_index.get(token, set()):
                    matched_components_by_declaration[declaration_name].add(
                        component_id
                    )
        excluded = {
            entity["gate_declaration"],
            entity["planned_close_declaration"],
            *(row["declaration"] for row in entity["assembly_basis"]),
            *(
                entity_index[dependency_id]["gate_declaration"]
                for dependency_id in entity["depends_on"]
                if dependency_id in entity_index
            ),
            *owned_declaration_names_by_entity.get(entity["entity_id"], set()),
        }
        ranked: list[tuple[int, dict[str, Any]]] = []
        for declaration_name, matched_component_ids in (
            matched_components_by_declaration.items()
        ):
            if declaration_name in excluded:
                continue
            declaration = by_name.get(declaration_name)
            if declaration is None or declaration.kind not in {
                "theorem",
                "lemma",
                "def",
                "abbrev",
                "opaque",
            }:
                continue
            if re.match(r"\s*private\b", declaration.text):
                continue
            producer_entity_id = module_to_entity.get(declaration.module)
            if producer_entity_id in entity_index:
                producer = entity_index[producer_entity_id]
                public_outputs = {producer["planned_close_declaration"]}
                existing_producer = producer.get("existing_producer")
                if isinstance(existing_producer, dict) and isinstance(
                    existing_producer.get("declaration"), str
                ):
                    public_outputs.add(existing_producer["declaration"])
                if declaration_name not in public_outputs:
                    continue
            producer_state = (
                entity_index[producer_entity_id]["state"]
                if producer_entity_id in entity_index
                else None
            )
            root_reachable = declaration.module in reachable_modules
            consumers = sorted(
                basis_consumers_by_declaration.get(declaration_name, set())
            )
            score = (
                100 * len(matched_component_ids)
                + (80 if producer_state == "kernel-only" else 0)
                + (35 if root_reachable else 0)
                + (20 if declaration.kind in {"theorem", "lemma"} else 0)
                + min(20, 4 * len(consumers))
            )
            ranked.append(
                (
                    score,
                    {
                        "declaration": declaration_name,
                        "kind": declaration.kind,
                        "path": declaration.path.replace("\\", "/"),
                        "line": declaration.line,
                        "declaration_sha256": sha256_bytes(
                            declaration.text.encode("utf-8")
                        ),
                        "matched_component_ids": sorted(matched_component_ids),
                        "root_reachable": root_reachable,
                        "producer_entity_id": producer_entity_id,
                        "producer_state": producer_state,
                        "basis_consumer_entity_ids": consumers,
                        "score": score,
                    },
                )
            )
        entity["existing_evidence_candidates"] = [
            row
            for _, row in sorted(
                ranked,
                key=lambda item: (-item[0], item[1]["declaration"]),
            )[:8]
        ]

    for entity in entities:
        unit_declarations = [
            declaration
            for module in entity["modules"]
            for declaration in declarations_by_module.get(module, [])
        ]
        gate = by_name.get(entity["gate_declaration"])
        close = by_name.get(entity["planned_close_declaration"])
        is_existing_producer = entity["gate_kind"] == "existing-producer"
        entity["interface_materialized"] = (
            gate is not None
            and (
                is_existing_producer
                or (gate.is_gate and gate.module == entity["entry_module"])
            )
        )
        entity["close_materialized"] = (
            close is not None
            and (
                is_existing_producer
                or close.module in set(entity["modules"])
            )
        )
        entity["materialized"] = is_existing_producer or (
            entity["interface_materialized"] and entity["close_materialized"]
        )
        interface_component_errors: list[str] = []
        gate_cone: set[str] = set()
        used_interface_component_closure: set[str] = set()
        component_foundation_declarations: set[str] = set()
        basis_foundation_declarations: set[str] = set()
        child_gate_declarations: set[str] = set()
        child_close_declarations: set[str] = set()
        child_component_declarations: set[str] = set()
        child_component_foundation_declarations: set[str] = set()
        child_semantic_declarations: set[str] = set()
        sealed_child_gate_implementation_cone: set[str] = set()
        if entity["interface_materialized"] and entity["gate_kind"] not in {
            "expansion",
            "existing-producer",
        } and not entity["sealed_kernel_dependency"]:
            component_declarations = {
                components[component_id]["declaration"]
                for component_id in entity["semantic_component_closure_ids"]
                if component_id in components
                and components[component_id]["declaration"] is not None
            }
            component_foundation_declarations = {
                declaration_name
                for component_id in entity["semantic_component_closure_ids"]
                if component_id in components
                for declaration_name in components[component_id].get(
                    "foundation_declarations", []
                )
            }
            child_gate_declarations = {
                entity_index[dependency_id]["gate_declaration"]
                for dependency_id in entity["depends_on"]
                if dependency_id in entity_index
            }
            child_close_declarations = {
                entity_index[dependency_id]["planned_close_declaration"]
                for dependency_id in entity["depends_on"]
                if dependency_id in entity_index
            }
            child_component_declarations = {
                components[component_id]["declaration"]
                for dependency_id in entity["depends_on"]
                if dependency_id in entity_index
                for component_id in entity_index[dependency_id][
                    "semantic_component_closure_ids"
                ]
                if component_id in components
                and components[component_id]["declaration"] is not None
            }
            child_component_foundation_declarations = {
                declaration_name
                for dependency_id in entity["depends_on"]
                if dependency_id in entity_index
                for component_id in entity_index[dependency_id][
                    "semantic_component_closure_ids"
                ]
                if component_id in components
                for declaration_name in components[component_id].get(
                    "foundation_declarations", []
                )
            }
            child_semantic_declarations = {
                declaration_name
                for dependency_id in entity["depends_on"]
                if dependency_id in entity_index
                for declaration_name in entity_index[dependency_id].get(
                    "semantic_declarations", []
                )
            }
            sealed_child_gate_implementation_cone = (
                _sealed_child_gate_implementation_cone(
                    entity,
                    entity_index,
                    direct,
                )
            )
            basis_names = {row["declaration"] for row in entity["assembly_basis"]}
            basis_foundation_declarations = {
                declaration_name
                for row in entity["assembly_basis"]
                for declaration_name in row.get(
                    "signature_foundation_declarations", []
                )
            }
            semantic_boundaries = (
                component_declarations
                | component_foundation_declarations
                | set(entity["foundation_declarations"])
                | child_gate_declarations
                | child_component_declarations
                | child_component_foundation_declarations
                | child_semantic_declarations
                | set(entity["semantic_declarations"])
                | basis_names
                | basis_foundation_declarations
            )
            gate_cone = _dependency_cone(
                entity["gate_declaration"], direct, stop_at=semantic_boundaries
            )
            semantic_declaration_cone: set[str] = set()
            for semantic_declaration in entity["semantic_declarations"]:
                semantic_declaration_cone.update(
                    _dependency_cone(
                        semantic_declaration,
                        direct,
                        stop_at=semantic_boundaries - {semantic_declaration},
                    )
                )
            used_component_ids = {
                component_id
                for declaration in gate_cone | semantic_declaration_cone
                for component_id in component_ids_by_declaration.get(declaration, ())
            }
            for basis_row in entity["assembly_basis"]:
                if basis_row["declaration"] in gate_cone:
                    used_component_ids.update(basis_row["component_ids"])
            # Lean's elaborated dependency graph flattens dependencies of a
            # transparent component body into the surrounding Gate/helper
            # declaration.  Once that exact registered component has been
            # detected as used, its already-validated implementation cone is
            # a boundary here; otherwise its internal proof constants are
            # misreported as new Gate-interface objects.  Restrict this to
            # component declarations actually reached above so unused profile
            # rows remain fail-closed.
            used_component_implementation_cone: set[str] = set()
            for component_id in used_component_ids:
                component_declaration = components[component_id].get("declaration")
                if component_declaration is not None:
                    used_component_implementation_cone.update(
                        _dependency_cone(component_declaration, direct)
                    )
            used_interface_component_closure = set(
                semantic_component_closure(sorted(used_component_ids))
            )
            missing_interface_components = sorted(
                component["id"]
                for component in entity["semantic_components"]
                if component["declaration"] is not None
                and component["id"] not in used_interface_component_closure
                and not (
                    component.get("materialization_kind") == "close-theorem"
                    and component.get("producer_entity_id") == entity["entity_id"]
                    and component.get("planned_declaration")
                    == entity["planned_close_declaration"]
                )
                and not (
                    component.get("materialization_kind") == "semantic-definition"
                    and component.get("producer_entity_id") == entity["entity_id"]
                    and component.get("planned_declaration")
                    in set(entity["semantic_declarations"])
                )
            )
            if missing_interface_components:
                interface_component_errors.append(
                    "gate interface does not depend on declared semantic components: "
                    + ", ".join(missing_interface_components)
                )
            def _covered_structure_projection(declaration_name: str) -> bool:
                """Recognize only parser-generated fields of a registered structure.

                ``lean_graph`` represents a structure projection as a ``def``
                carrying the exact source block of its generating structure and
                records that structure as its sole direct dependency.  Once the
                structure is an explicit semantic boundary, the projection is a
                field access on that same registered object, not a new mathematical
                object.  Requiring the identical source block and singleton
                structure/class dependency keeps ordinary one-step definitions
                fail-closed.
                """
                projection = by_name.get(declaration_name)
                if projection is None or projection.kind != "def":
                    return False
                parents = set(direct.get(declaration_name, set()))
                if len(parents) != 1:
                    return False
                parent_name = next(iter(parents))
                if parent_name not in semantic_boundaries:
                    return False
                parent = by_name.get(parent_name)
                return bool(
                    parent is not None
                    and parent.kind in {"structure", "class"}
                    and projection.path == parent.path
                    and projection.text == parent.text
                )

            hidden_interface_dependencies = sorted(
                declaration_name
                for declaration_name in (
                    gate_cone | semantic_declaration_cone
                ) - {entity["gate_declaration"]}
                if declaration_name not in semantic_boundaries
                and declaration_name not in used_component_implementation_cone
                and declaration_name not in sealed_child_gate_implementation_cone
                and not _covered_structure_projection(declaration_name)
            )
            if hidden_interface_dependencies:
                interface_component_errors.append(
                    "gate interface has unregistered semantic dependencies; register each "
                    "mathematical object as a component or child gate: "
                    + ", ".join(hidden_interface_dependencies)
                )
        entity["semantic_interface_errors"] = interface_component_errors
        extra_gates = sorted(
            item.name for item in unit_declarations
            if item.is_gate and item.name != entity["gate_declaration"]
        )
        if extra_gates:
            errors.append(f"entity {entity['entity_id']} exposes extra gates: {', '.join(extra_gates)}")

        derived_entities: set[str] = set()
        if entity["close_materialized"] and not is_existing_producer:
            local_names = {item.name for item in unit_declarations}
            basis_names = {row["declaration"] for row in entity["assembly_basis"]}
            contract_component_declarations = {
                components[component_id]["declaration"]
                for component_id in entity["semantic_component_closure_ids"]
                if component_id in components
                and components[component_id]["declaration"] is not None
            }
            entity_boundaries = (
                all_owned_declaration_names
                - owned_declaration_names_by_entity.get(entity["entity_id"], set())
            )
            existing_producer_boundaries = (
                existing_producer_boundaries_all - {entity["gate_declaration"]}
            )
            # The target gate and its registered semantic components are
            # already checked by the bidirectional interface-closure pass
            # above.  They are proof-cone boundaries, not invitations to
            # recursively re-formalize their implementation dependencies.
            # Likewise, a pinned assembly-basis theorem is existing library
            # evidence: the atomic gate must consume it exactly, while its own
            # kernel replay is handled by the focused build/check.
            proof_boundaries = (
                basis_names
                | entity_boundaries
                | existing_producer_boundaries
                | {entity["gate_declaration"]}
                | contract_component_declarations
                | component_foundation_declarations
                | basis_foundation_declarations
                | child_gate_declarations
                | child_close_declarations
                | child_component_declarations
                | child_component_foundation_declarations
                | child_semantic_declarations
                # The Gate interface has already passed the independent,
                # bidirectional component/child/foundation validation above.
                # A close theorem repeats that exact binder telescope, so its
                # validated interface cone is a proof boundary.  Without this
                # boundary the implementation scan recursively re-reports the
                # entire interface as hundreds of unrelated proof-body
                # dependencies.  Interface mistakes still fail closed through
                # ``interface_component_errors`` below.
                | gate_cone
                # A gate-local semantic definition is admitted only after the
                # manifest parser has proved that it is a self-produced recipe
                # output of this exact entity.  Its transparent body is then
                # replayed by the focused build/check; it is a proof-cone
                # boundary just like a registered external semantic
                # declaration, not a request to re-register its transitive
                # implementation closure as hundreds of ambient components.
                | set(entity["semantic_declarations"])
            )
            cone = _proof_dependency_frontier(
                entity["planned_close_declaration"],
                direct,
                declarations_by_name=by_name,
                local_modules=set(entity["modules"]),
                stop_at=proof_boundaries,
            )
            # A declared semantic output is a boundary for the external proof
            # cone, but its gate-local type/body dependencies are still real
            # consumed declarations and must count toward the local budget.
            local_semantic_cone = _local_semantic_dependency_cone(
                entity["semantic_declarations"],
                direct,
                proof_boundaries=proof_boundaries,
                local_names=local_names,
            )
            implementation_cone = cone | gate_cone | local_semantic_cone | {
                components[component_id]["declaration"]
                for component_id in used_interface_component_closure
                if component_id in components
                and components[component_id]["declaration"] is not None
            }
            # Structure projections are generated by Lean from one authored
            # local structure declaration.  The source parser materializes
            # them as synthetic ``def`` rows so receiver notation can resolve,
            # but they are neither independent helpers nor extra authored
            # declarations.  Once the parent structure is in the exact
            # implementation cone, admit only projections carrying the
            # parser's sealed fingerprint: same source block/path/module and
            # the parent structure as their sole identifier token.
            generated_projection_parents: dict[str, str] = {}
            for local_name in local_names:
                projection = by_name.get(local_name)
                if projection is None or projection.kind != "def" or "." not in local_name:
                    continue
                parent_name = local_name.rsplit(".", 1)[0]
                parent = by_name.get(parent_name)
                if (
                    parent is not None
                    and parent.kind in {"structure", "class"}
                    and projection.module == parent.module
                    and projection.path == parent.path
                    and projection.text == parent.text
                    and tuple(projection.identifier_tokens) == (parent_name,)
                ):
                    generated_projection_parents[local_name] = parent_name
            used_generated_projections = {
                projection_name
                for projection_name, parent_name in generated_projection_parents.items()
                if parent_name in implementation_cone
            }
            implementation_cone |= used_generated_projections
            unused = sorted(local_names - implementation_cone)
            entity["unused_local_declarations"] = unused
            # The gate interface and its close theorem are mandatory lifecycle
            # declarations, not gate-local proof helpers.  The manifest budget
            # measures the additional definitions/lemmas introduced to carry
            # out the proof.  Counting the two lifecycle declarations made the
            # minimum useful budget two and incorrectly rejected materialized
            # semantic records plus their constructor/projection definitions.
            lifecycle_declarations = {
                entity["gate_declaration"],
                entity["planned_close_declaration"],
            }
            local_cone = (
                (local_names & implementation_cone)
                - lifecycle_declarations
                - used_generated_projections
            )
            entity["proof_cone_local_declaration_count"] = len(local_cone)
            line_count = sum(
                len(
                    (paths.root / sources[module]["path"])
                    .read_text(encoding="utf-8", errors="replace")
                    .splitlines()
                )
                for module in entity["modules"]
            )
            entity["source_line_count"] = line_count
            for dependency_name in cone:
                dependency = by_name.get(dependency_name)
                if dependency is None:
                    continue
                dependency_entity = module_to_entity.get(dependency.module)
                if dependency_entity is None:
                    dependency_entity = gate_to_entity.get(dependency_name)
                if dependency_entity is not None and dependency_entity != entity["entity_id"]:
                    derived_entities.add(dependency_entity)
            # A child may export a transparent semantic helper consumed
            # directly by the parent's Gate interface.  Its registered
            # producer is a real dependency even when the close theorem is not
            # (and should not be) applied as a dummy proof step.
            derived_entities.update(
                _interface_component_dependency_entities(
                    used_interface_component_closure,
                    components,
                    direct_dependency_ids=entity["depends_on"],
                    entity_index=entity_index,
                    current_entity_id=entity["entity_id"],
                )
            )
            unplanned_external = sorted(
                dependency_name
                for dependency_name in cone
                if dependency_name in by_name
                and by_name[dependency_name].module not in set(entity["modules"])
                and module_to_entity.get(by_name[dependency_name].module) is None
                and dependency_name not in proof_boundaries
            )
            entity["unplanned_external_dependencies"] = unplanned_external
            scope_errors: list[str] = []
            if gate is not None and close is not None:
                gate_parameters = _declaration_parameter_prefix(gate)
                close_parameters = _declaration_parameter_prefix(close)
                if close_parameters != gate_parameters:
                    scope_errors.append(
                        "close declaration binder telescope differs from the gate; an extra "
                        "proof hypothesis cannot certify a premise-free producer: "
                        f"gate={gate_parameters!r}, close={close_parameters!r}"
                    )
            if unused:
                scope_errors.append("unused local declarations: " + ", ".join(unused))
            if len(local_cone) > entity["max_local_declarations"]:
                scope_errors.append("local proof cone exceeds max_local_declarations")
            if line_count > entity["max_source_lines"]:
                scope_errors.append("gate folder exceeds max_source_lines")
            if unplanned_external:
                scope_errors.append("unplanned external dependencies: " + ", ".join(unplanned_external))
            scope_errors.extend(interface_component_errors)
            if entity["sealed_kernel_dependency"]:
                scope_errors = []
            entity["scope_errors"] = scope_errors
        else:
            entity["unused_local_declarations"] = []
            entity["proof_cone_local_declaration_count"] = 0
            entity["source_line_count"] = 0
            entity["unplanned_external_dependencies"] = []
            entity["scope_errors"] = []

        entity["derived_dependencies"] = sorted(derived_entities)
        entity["dependency_alignment"] = _implementation_dependencies_align(
            entity["depends_on"],
            derived_entities,
            sealed_kernel_dependency=entity["sealed_kernel_dependency"],
        )
        implementation_touched = any(
            path.startswith(entity["folder"] + "/") and path.lower().endswith(".lean")
            for path in staged_paths
        )
        strict_materialization = (
            focus_entity_id == entity["entity_id"]
            or implementation_touched
            or entity["state"] == "kernel-only"
        )
        if entity["gate_kind"] == "expansion" and strict_materialization:
            errors.append(
                f"entity {entity['entity_id']} requires semantic expansion before any Lean implementation"
            )
            strict_materialization = False
        if strict_materialization:
            if not entity["materialized"]:
                errors.append(f"entity {entity['entity_id']} is not fully materialized")
            elif (
                entity["gate_kind"] != "existing-producer"
                and entity["gate_declaration"]
                not in direct.get(entity["planned_close_declaration"], set())
                and not _close_literally_states_gate_body(gate, close)
            ):
                errors.append(f"entity {entity['entity_id']} close theorem does not prove its gate")
            if entity["materialized"] and not entity["dependency_alignment"]:
                errors.append(
                    f"entity {entity['entity_id']} implementation dependencies differ from plan; "
                    f"planned={entity['depends_on']}, actual={entity['derived_dependencies']}"
                )
            errors.extend(f"entity {entity['entity_id']} minimal proof cone: {item}" for item in entity["scope_errors"])
        elif entity["materialized"] and (not entity["dependency_alignment"] or entity["scope_errors"]):
            warnings.append(f"entity {entity['entity_id']} is materialized but not build-ready")

        if entity["state"] == "kernel-only":
            if entity["gate_kind"] == "expansion":
                errors.append(
                    f"expansion entity cannot be promoted kernel-only: {entity['entity_id']}"
                )
            status_row = statuses[entity["entity_id"]]
            if status_row.get("close_declaration") != entity["planned_close_declaration"]:
                errors.append(f"kernel-only close declaration drifted: {entity['entity_id']}")
            evidence = status_row.get("kernel_evidence")
            if not isinstance(evidence, dict):
                errors.append(f"kernel-only entity lacks evidence: {entity['entity_id']}")
            else:
                try:
                    receipt = resolve_inside(paths.root, _text(evidence.get("receipt_path"), "receipt_path"), must_exist=True)
                    unit_dir = resolve_inside(paths.root, entity["folder"], must_exist=True)
                    if not _inside(receipt, unit_dir):
                        raise ValidationError("kernel receipt is outside entity folder")
                    if sha256_file(receipt) != _text(evidence.get("receipt_sha256"), "receipt_sha256").lower():
                        raise ValidationError("kernel receipt hash drifted")
                    receipt_payload = load_json_stable(receipt)
                    if not isinstance(receipt_payload, dict):
                        raise ValidationError("kernel receipt must be an object")
                    validate_kernel_receipt_contract(
                        project_root=paths.root,
                        lean_root=config.lean_root,
                        checks_path=paths.checks,
                        entry_module=entity["entry_module"],
                        receipt_payload=receipt_payload,
                        allowed_lake_build_roots=config.allowed_lake_build_roots,
                    )
                except (ValidationError, OSError, json.JSONDecodeError) as exc:
                    message = f"kernel-only entity {entity['entity_id']}: {exc}"
                    if (
                        allow_focused_kernel_only
                        and focus_entity_id == entity["entity_id"]
                    ):
                        warnings.append(message + "; reverification may repair it")
                    else:
                        errors.append(message)

    if lock is None:
        warnings.append("Lean semantic plan is not frozen; no compiler may start")
        if focus_paths is not None or staged_only:
            errors.append("Lean semantic plan is not frozen")
    else:
        if validation_scope_entity_ids is not None:
            locked_component_hashes = lock.get("semantic_component_sha256s")
            if not isinstance(locked_component_hashes, dict):
                errors.append(
                    "frozen plan predates claim-scoped drift detection; refreeze with the current Proof Engine"
                )
            else:
                try:
                    relevant_component_ids = component_scope_ids or set()
                    current_component_hashes = _raw_semantic_component_hashes(
                        config, relevant_component_ids
                    )
                    changed_components = sorted(
                        component_id
                        for component_id in relevant_component_ids
                        if current_component_hashes.get(component_id)
                        != locked_component_hashes.get(component_id)
                    )
                    if changed_components:
                        errors.append(
                            "true semantic component drift inside claimed closure: "
                            + ", ".join(changed_components)
                        )
                except ValidationError as exc:
                    errors.append(f"cannot classify semantic component drift: {exc}")
        elif sha256_file(config.semantic_components_path) != lock["semantic_components_sha256"]:
            errors.append(
                "Lean semantic component registry drifted; review and refreeze before building"
            )
        current = {item["manifest"]: item["manifest_sha256"] for item in entities}
        if validation_scope_entity_ids is not None and isinstance(locked_contracts, dict):
            expected = {
                locked_contracts[entity_id]["manifest"]: locked_contracts[entity_id][
                    "manifest_sha256"
                ]
                for entity_id in validation_scope_entity_ids
            }
            if current != expected:
                changed_entities = sorted(
                    entity_id
                    for entity_id in validation_scope_entity_ids
                    if current.get(locked_contracts[entity_id]["manifest"])
                    != locked_contracts[entity_id]["manifest_sha256"]
                )
                errors.append(
                    "true manifest drift inside claimed closure: "
                    + ", ".join(changed_entities)
                )
            roots = [focus_entity_id]
        else:
            if current != lock["manifests"]:
                errors.append("Lean semantic plan drifted; review and refreeze before building")
            roots = lock["root_entities"]
        reachable_entities: set[str] = set()
        queue = deque(root for root in roots if root in entity_index)
        while queue:
            entity_id = queue.popleft()
            if entity_id in reachable_entities:
                continue
            if entity_id not in entity_index:
                continue
            reachable_entities.add(entity_id)
            queue.extend(entity_index[entity_id]["depends_on"])
        outside = sorted(set(entity_index) - reachable_entities)
        if outside:
            errors.append("entities outside frozen main chain: " + ", ".join(outside))

    for entity in entities:
        blockers = sorted(
            dependency for dependency in entity["depends_on"]
            if dependency in entity_index and entity_index[dependency]["state"] != "kernel-only"
        )
        entity["blocked_by"] = blockers
        entity["expansion_required"] = entity["gate_kind"] == "expansion"
        entity["lifecycle_phase"] = (
            "kernel-only-earned"
            if entity["state"] == "kernel-only"
            else "needs-correction"
            if entity["state"] == "needs-correction"
            else "expansion-unresolved"
            if entity["gate_kind"] == "expansion"
            else "assembly-ready"
            if entity["gate_kind"] == "composite" and not blockers
            else "kernelization-ready"
            if not blockers
            else "decomposed-open"
        )
        entity["actionable"] = (
            entity["state"] == "open"
            and entity["gate_kind"] != "expansion"
            and not blockers
        )
        entity["execution_ready"] = (
            entity["actionable"]
            and entity["materialized"]
        )

    # A focused worker validates only its frozen dependency closure.  Gates
    # owned by concurrently edited sibling branches are intentionally absent
    # from `gate_to_entity`; treating them as unmanaged would turn harmless
    # ambient work into a false correctness failure for this claim.
    unmanaged = (
        []
        if validation_scope_entity_ids is not None
        else sorted(gate_names - set(gate_to_entity))
    )
    for gate_name in unmanaged:
        gate = by_name[gate_name]
        normalized = gate.path.replace("\\", "/")
        if (
            config.require_managed_existing_gates
            or (focus_paths is not None and normalized in focus_paths)
            or (staged_only and normalized in staged_paths)
        ):
            errors.append(f"Lean gate has no semantic entity folder: {gate_name} ({gate.path})")
    if unmanaged and not config.require_managed_existing_gates:
        warnings.append(f"{len(unmanaged)} pre-adoption gates remain semantic debt")

    if focus_entity_id is not None:
        entity = entity_index.get(focus_entity_id)
        if entity is None:
            errors.append(f"unknown Lean gate entity: {focus_entity_id}")
        else:
            if entity["state"] == "needs-correction" and not (
                _allow_focused_proof_closure_correction_quarantine(
                    entity_state=entity["state"],
                    entity_id=entity["entity_id"],
                    focus_entity_id=focus_entity_id,
                    proposal_entity_id=proof_closure_proposal_entity_id,
                    proposal_claim_mode=proof_closure_proposal_claim_mode,
                    validated_attestation_baseline_entity_ids=(
                        validated_proof_closure_attestation_baseline_entity_ids
                    ),
                )
            ):
                errors.append(
                    f"entity {focus_entity_id} is quarantined by a review-discovered contract error"
                )
            if entity["state"] == "kernel-only" and not allow_focused_kernel_only:
                errors.append(f"entity is already kernel-only: {focus_entity_id}")
            if entity["gate_kind"] == "expansion":
                errors.append(
                    f"entity {focus_entity_id} requires expansion; create and freeze its child gate DAG before building"
                )
            if entity["blocked_by"]:
                errors.append(
                    f"entity {focus_entity_id} is blocked; kernel-close first: "
                    + ", ".join(entity["blocked_by"])
                )
            if not entity["materialized"]:
                errors.append(f"entity is not fully materialized: {focus_entity_id}")
            allowed = set(entity["modules"])
            for path in focus_paths or set():
                modules = modules_by_path.get(path, set())
                if modules and not modules <= allowed:
                    errors.append(f"build input is outside entity {focus_entity_id}: {path}")

    return sorted(entities, key=lambda item: item["entity_id"]), gate_to_entity, module_to_entity, errors, warnings


def render_entity_workcards(payload: dict[str, Any], output_dir: Path) -> dict[Path, bytes]:
    result: dict[Path, bytes] = {}
    for entity in payload.get("semantic_entities", []):
        lines = [
            f"# {entity['entity_id']}: {entity['canonical_name']}",
            "",
            "Generated from the frozen semantic plan. Do not edit this workcard.",
            "",
            "## Exact target",
            "",
            entity["mathematical_definition"]["statement"],
            "",
            f"- variables: {entity['mathematical_definition']['variables']}",
            f"- object: {entity['mathematical_definition']['semantic_profile']['object']}",
            f"- scope: {entity['mathematical_definition']['semantic_profile']['scope']}",
            f"- normalization: {entity['mathematical_definition']['semantic_profile']['normalization']}",
            f"- evidence: `{entity['semantic_reference_id']}`",
            f"- gate kind: `{entity['gate_kind']}`",
            "",
            "## Machine-bound semantic components",
            "",
        ]
        for component in entity["semantic_components"]:
            lines.append(
                f"- `{component['id']}` ({', '.join(component['roles'])}; "
                f"{component['evidence_kind']})"
            )
            if component["evidence_kind"] == "lean-definition":
                lines.extend(
                    [
                        f"  - Lean definition: `{component['declaration']}`",
                        f"  - declaration SHA-256: `{component['declaration_sha256']}`",
                    ]
                )
            else:
                lines.append(f"  - pinned reference: `{component['reference_id']}`")
            lines.append(f"  - mathematical definition: {component['definition']}")
        lines.extend(
            [
                "",
                "These IDs are canonical project entities. A carrier, scope, or normalization "
                "change requires a recipe transport theorem whose Lean signature binds both "
                "the source and target component declarations.",
                "",
            "## Stable Lean contract",
            "",
            f"- entry module: `{entity['entry_module']}`",
            f"- gate declaration: `{entity['gate_declaration']}`",
            f"- close declaration: `{entity['planned_close_declaration']}`",
            f"- folder: `{entity['folder']}`",
            "",
            "## Dependency bindings",
            "",
            ]
        )
        if entity["dependencies"]:
            for dependency in entity["dependencies"]:
                lines.append(
                    f"- `{dependency['entity_id']}` via `{dependency['reference_id']}`: "
                    f"{dependency['role']}"
                )
        else:
            lines.append("- no semantic sub-gates")
        lines.extend(["", "## Existing assembly basis", ""])
        if entity["assembly_basis"]:
            for basis in entity["assembly_basis"]:
                suffix = f" (`{basis['check_id']}`)" if basis["check_id"] else ""
                source = basis["source"]
                location = (
                    f" at `{source['path']}:{source['line']}`" if source is not None else ""
                )
                lines.append(
                    f"- `{basis['declaration']}`{suffix}{location}: {basis['role']}"
                )
                if basis["declaration_sha256"]:
                    lines.append(f"  - declaration SHA-256: `{basis['declaration_sha256']}`")
        else:
            lines.append("- none")
        lines.extend(["", "## Indexed existing-evidence candidates", ""])
        candidates = entity.get("existing_evidence_candidates", [])
        if candidates:
            lines.append(
                "Generated once from the parser signature index; review before binding. "
                "These rows are not dependencies and earn no proof credit by themselves."
            )
            lines.append("")
            for candidate in candidates:
                producer = candidate.get("producer_entity_id") or "sealed-library"
                state = candidate.get("producer_state") or (
                    "root-reachable" if candidate.get("root_reachable") else "unsealed"
                )
                lines.append(
                    f"- `{candidate['declaration']}` at "
                    f"`{candidate['path']}:{candidate['line']}` "
                    f"(producer `{producer}`, state `{state}`, score "
                    f"{candidate['score']})"
                )
                lines.append(
                    "  - matched components: "
                    + ", ".join(
                        f"`{component_id}`"
                        for component_id in candidate["matched_component_ids"]
                    )
                )
                if candidate["basis_consumer_entity_ids"]:
                    lines.append(
                        "  - already consumed by: "
                        + ", ".join(
                            f"`{consumer}`"
                            for consumer in candidate["basis_consumer_entity_ids"]
                        )
                    )
        else:
            lines.append("- no high-confidence signature match in the current index")
        if entity["gate_kind"] == "expansion":
            lines.extend(["", "## Expansion required", ""])
            lines.append(entity["expansion_contract"]["completion_rule"])
            lines.extend(
                [
                    "",
                    "This folder is planning-only. Do not write Lean here. Each proposed child "
                    "must pass and sign the adversarial fresh-agent atomicity protocol before "
                    "this node may be replaced by a composite. If a fresh worker would still "
                    "need to reread the paper, search the repository, invent a variable map, or "
                    "discover another mathematical subgoal, that child is itself an expansion.",
                ]
            )
            lines.append("")
            for action in entity["expansion_contract"]["unresolved_actions"]:
                lines.extend(
                    [
                        f"### {action['id']}",
                        "",
                        f"- question: {action['question']}",
                        f"- evidence: `{action['reference_id']}`",
                        f"- expected child gates: {action['expected_children']}",
                        f"- completion evidence: {action['completion_evidence']}",
                        "",
                    ]
                )
        else:
            lines.extend(["", "## Proof recipe", ""])
            for step in entity["proof_recipe"]:
                rendered_conditions: list[str] = []
                for item in step["side_conditions"]:
                    if isinstance(item, str):
                        if entity["state"] != "kernel-only":
                            raise ValidationError(
                                "unstructured proof-recipe side condition escaped validation"
                            )
                        rendered_conditions.append(
                            f"{item} <- sealed kernel receipt contract"
                        )
                        continue
                    if not isinstance(item, dict) or not isinstance(
                        item.get("condition"), str
                    ):
                        raise ValidationError(
                            "proof-recipe side condition cannot be rendered"
                        )
                    if item.get("reviewer_bound_legacy") is True:
                        rendered_conditions.append(
                            f"{item['condition']} <- signed reviewer-bound legacy condition"
                        )
                        continue
                    if not isinstance(item.get("discharged_by"), str):
                        raise ValidationError(
                            "structured proof-recipe side condition has no discharger"
                        )
                    rendered_conditions.append(
                        f"{item['condition']} <- {item['discharged_by']}"
                    )
                condition_text = "; ".join(rendered_conditions) or "none"
                binding_text = "; ".join(
                    f"{item['source']} as {item['role']} via {item['instantiation']}"
                    for item in step["bindings"]
                )
                lines.extend(
                    [
                        f"### {step['id']}: {step['operation']}",
                        "",
                        f"- operation kind: `{step['operation_kind']}`",
                        f"- uses: {', '.join(f'`{item}`' for item in step['uses'])}",
                        f"- bindings: {binding_text}",
                        f"- transformation: {step['transformation']}",
                        f"- output: {step['output']}",
                        f"- output type: `{step['output_type']}`",
                        "- output semantic components: "
                        + ", ".join(f"`{item}`" for item in step["output_component_ids"]),
                        f"- side conditions: {condition_text}",
                        f"- evidence: `{step['reference_id']}`",
                        f"- produces: `{step['produces'] or '-'}`",
                        "",
                    ]
                )
                if step["semantic_transports"]:
                    lines.append("- semantic transports:")
                    for transport in step["semantic_transports"]:
                        lines.append(
                            "  - "
                            f"`{transport['source_component_id']}` -> "
                            f"`{transport['target_component_id']}` via "
                            f"`{transport['evidence']}`"
                        )
                    lines.append("")
            attestation = entity["adversarial_atomicity_attestation"]
            if attestation is None:
                lines.extend(
                    [
                        "## Optional atomicity note",
                        "",
                        "No separate review certificate is required. The exact frozen Gate, "
                        "dependency closure, focused source checks, kernel compilation, axiom "
                        "audit, and receipt are the execution boundary. If implementation "
                        "exposes a hidden subgoal, the same owner must expand it in place.",
                        "",
                    ]
                )
            else:
                lines.extend(
                    [
                        "## Signed adversarial atomicity protocol",
                        "",
                        f"> {attestation['statement']}",
                        "",
                        f"- reviewer: `{attestation['reviewer']}`",
                        f"- reviewed at: `{attestation['reviewed_at_utc']}`",
                        f"- review mode: `{attestation['review_mode']}`",
                        f"- signed contract SHA-256: `{attestation['contract_sha256']}`",
                        "- unresolved risks: none",
                        "",
                        "### Fresh-agent simulation",
                        "",
                        attestation["review"]["fresh_agent_simulation"],
                        "",
                        "### Failure probe",
                        "",
                        attestation["review"]["failure_probe"],
                        "",
                        "### Black-box audit",
                        "",
                        attestation["review"]["black_box_audit"],
                        "",
                        "### Worker stop rule",
                        "",
                        "Before editing, the assigned worker must independently check this signed "
                        "protocol. If any required theorem, variable map, side condition, or proof "
                        "action is missing, the worker must not improvise: demote this gate to an "
                        "expansion and record the newly exposed child obligations.",
                        "",
                    ]
                )
        lines.extend(
            [
                "## Scope budget",
                "",
                f"- local declarations: at most {entity['max_local_declarations']}",
                f"- source lines: at most {entity['max_source_lines']}",
                "- every local declaration must be in the close theorem dependency cone",
                "- every external project declaration must be planned as a dependency or basis",
                "",
                "## Current status",
                "",
                f"- state: {entity['state']}",
                f"- blocked by: {', '.join(entity['blocked_by']) or 'none'}",
                f"- expansion required: {entity['expansion_required']}",
                f"- materialized: {entity['materialized']}",
                "",
            ]
        )
        safe = "".join(character if character.isalnum() or character in "-_" else "_" for character in entity["entity_id"])
        result[output_dir / f"{safe}.md"] = "\n".join(lines).encode("utf-8")
    return result
