from __future__ import annotations

import argparse
import copy
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any

from .errors import ProofEngineError, ValidationError
from .build_gate import run_project_build
from .build_resources import run_build_resource_self_check
from .compiler_hook import ALLOW_ENV, install_compiler_hook
from .definitions import (
    CONTRACT_COVERAGE,
    DEFINITION_IDENTITY_FIELDS,
    DEFINITION_IMPORT_FIELDS,
    _consumer_registries,
    _dependency_closure,
    _validate_contract_content,
    _validate_definition_claim_guards,
    _validate_definition_content,
    _validate_definition_graph,
    consumer_identity_sha256,
    contract_identity_sha256,
    definition_identity_sha256,
)
from .gates import (
    _assertion_evidence_policies,
    _positive_edge_assertion_subject,
    _validate_assertion_evidence,
    _verify_references,
    assertion_evidence_enabled,
    assertion_subject_sha256,
    check_project,
    kernel_composition_contract_for_edge,
)
from .installer import require_latest_release, update_from_github
from .lean_graph import (
    INDEPENDENT_REVIEW_CORRECTION_CHAIN_BLOCKER,
    _imports,
    _record_formalization_check_evidence,
    _run_entity_formalization_check,
    backfill_kernel_git_milestone,
    LEAN_PARSE_CACHE_SCHEMA_VERSION,
    _entity_unit_dir_from_manifest,
    _load_config,
    _manifest_contract_sha256,
    _manifest_semantic_fingerprint,
    _raw_semantic_component_hashes,
    _cached_lean_gate_reuse_candidates,
    active_lean_entity_claims,
    audit_lean_semantic_duplicates,
    build_lean_gate_reuse_index,
    cached_lean_gate_reuse_advice,
    claim_lean_entity,
    complete_lean_entity_decomposition,
    complete_lean_parent_wiring,
    existing_producer_build_check_id,
    flag_lean_contract_error,
    freeze_lean_plan,
    heartbeat_lean_entity_claim,
    initialize_lean_graph,
    inspect_lean_claim_drift,
    lean_agent_context_frontier,
    lean_owner_continuation_frontier,
    lean_claim_root_reachable_entity_ids,
    lean_work_coverage,
    lean_work_frontier,
    list_lean_contract_errors,
    milestone_lean_entity_claim,
    promote_lean_entity_kernel_only,
    prepare_lean_entity_build,
    propose_lean_proof_closure,
    publish_lean_expansion_contract_review,
    publish_lean_entity_attestation,
    rebind_lean_semantic_component_declaration,
    release_lean_entity_claim,
    reconcile_retired_lean_entities,
    reset_lean_ownership_after_host_restart,
    retire_manifestless_lean_duplicate,
    retire_lean_semantic_duplicate,
    retire_lean_contract_error_set,
    resolve_lean_contract_error,
    require_lean_entity_claim,
    run_claim_scope_metadata_whitespace_self_check,
    run_claim_scope_index_reconciliation_self_check,
    run_component_declaration_rebind_self_check,
    run_cached_formalization_target_self_check,
    run_claim_scoped_build_transaction_self_check,
    run_contract_correction_chain_self_check,
    run_contract_error_expansion_promotion_self_check,
    run_confined_retirement_self_check,
    run_declaration_namespace_self_check,
    run_decomposition_claim_overlap_self_check,
    run_existing_producer_build_contract_self_check,
    run_exact_gate_reuse_self_check,
    run_focused_claim_admission_lock_free_self_check,
    run_agent_context_recommendation_self_check,
    run_inline_kernelization_review_self_check,
    run_kernel_corridor_window_self_check,
    run_lean_advisory_coverage_lock_free_self_check,
    run_lean_claim_root_reachability_self_check,
    run_owner_claim_capacity_self_check,
    run_owner_continuity_self_check,
    run_review_context_bundle_self_check,
    run_proof_closure_claim_mode_self_check,
    run_runtime_hotfix_milestone_scope_self_check,
    install_pre_commit_hook,
    scan_lean_graph,
    upgrade_legacy_lean_plan_for_claims,
    write_lean_graph,
)
from .lean_entities import (
    GATE_OUTPUT_EVIDENCE_KINDS,
    SEMANTIC_COMPONENT_DECLARATION_KINDS,
    SEMANTIC_COMPONENT_ROLES,
    atomicity_attestation_contract_sha256,
    build_atomicity_attestation,
    run_atomicity_review_fail_closed_self_check,
    run_recipe_basis_component_source_self_check,
    validate_atomicity_review_is_affirmative,
    validate_atomicity_attestation,
)
from .io import (
    atomic_write_batch,
    canonical_bytes,
    load_json,
    load_json_stable,
    project_relative,
    require_nonempty_file,
    require_binding_artifact,
    read_statement_text,
    registry_lock,
    resolve_inside,
    run_registry_lock_stale_ticket_replace_permission_self_check,
    sha256_bytes,
    sha256_file,
    sha256_json,
    utc_now,
)
from .model import (
    claim_index,
    edge_index,
    reachable_claims,
    validate_attribution,
    validate_graph,
)
from .paths import ProjectPaths
from .status import build_status, render_markdown, status_files
from .trust_policy import (
    INDEPENDENT_REVIEW_VERDICT,
    edge_review_contract_sha256,
    independent_review_policy,
    validate_independent_edge_review,
)
from .transition import apply as apply_transition
from .transition import invalidate as invalidate_transition
from .transition import prepare as prepare_transition
from .version import __version__


EVIDENCE_CATEGORIES = {
    "references",
    "checks",
    "bindings",
    "strengths",
    "scopes",
    "resources",
    "routes",
}


def _project(args: argparse.Namespace) -> ProjectPaths:
    return ProjectPaths.discover(args.project)


def _write_graph(
    paths: ProjectPaths,
    graph: dict[str, Any],
    *,
    routes: dict[str, Any] | None = None,
) -> None:
    validate_graph(graph)
    if routes is None and paths.routes.exists():
        routes = load_json(paths.routes)
    status_json, status_md, _ = status_files(graph, routes)
    atomic_write_batch(
        {
            paths.generated_dir / "status.json": status_json,
            paths.generated_dir / "status.md": status_md,
            paths.graph: canonical_bytes(graph),
        },
        commit_last=paths.graph,
    )


def _attach(edge: dict[str, Any], category: str, item_id: str) -> None:
    if category not in EVIDENCE_CATEGORIES:
        raise ValidationError(f"invalid evidence category: {category}")
    evidence = edge.setdefault("evidence", {})
    values = evidence.setdefault(category, [])
    if not isinstance(values, list):
        raise ValidationError(f"edge evidence.{category} is malformed")
    if item_id not in values:
        values.append(item_id)
        values.sort()


def _edge_routes(edge: dict[str, Any]) -> list[str]:
    evidence = edge.get("evidence", {})
    values = evidence.get("routes", []) if isinstance(evidence, dict) else []
    if not isinstance(values, list) or not all(isinstance(item, str) for item in values):
        raise ValidationError(f"edge {edge['id']} evidence.routes is malformed")
    return values


def _append_item(
    paths: ProjectPaths,
    registry_path: Path,
    collection: str,
    item: dict[str, Any],
    *,
    edge_id: str | None = None,
    category: str | None = None,
) -> None:
    with registry_lock(paths.lock):
        payload = load_json(registry_path)
        items = payload.get(collection)
        if not isinstance(items, list):
            raise ValidationError(f"{registry_path.name}.{collection} is malformed")
        if any(existing.get("id") == item["id"] for existing in items if isinstance(existing, dict)):
            raise ValidationError(f"duplicate {collection} id: {item['id']}")
        items.append(item)
        writes: dict[Path, bytes] = {registry_path: canonical_bytes(payload)}
        commit_last = registry_path
        if edge_id is not None:
            if category is None:
                raise ValidationError("internal: attached registry item has no category")
            graph = load_json(paths.graph)
            edge = edge_index(graph).get(edge_id)
            if edge is None:
                raise ValidationError(f"unknown edge: {edge_id}")
            _attach(edge, category, item["id"])
            if category == "references":
                declared = item.get("declared_taint", [])
                if not isinstance(declared, list) or not all(
                    isinstance(value, str) and value for value in declared
                ):
                    raise ValidationError("reference declared_taint must be a string array")
                edge["taint"] = sorted(set(edge.get("taint", [])) | set(declared))
            validate_graph(graph)
            status_routes = payload if registry_path == paths.routes else load_json(paths.routes)
            status_json, status_md, _ = status_files(graph, status_routes)
            writes.update(
                {
                    paths.generated_dir / "status.json": status_json,
                    paths.generated_dir / "status.md": status_md,
                    paths.graph: canonical_bytes(graph),
                }
            )
            commit_last = paths.graph
        atomic_write_batch(writes, commit_last=commit_last)


def _replace_item(
    paths: ProjectPaths,
    registry_path: Path,
    collection: str,
    item: dict[str, Any],
    *,
    edge_id: str,
    category: str,
) -> None:
    """Replace one pinned registry item without detaching its graph evidence."""

    with registry_lock(paths.lock):
        payload = load_json(registry_path)
        items = payload.get(collection)
        if not isinstance(items, list):
            raise ValidationError(f"{registry_path.name}.{collection} is malformed")
        matches = [
            index
            for index, existing in enumerate(items)
            if isinstance(existing, dict) and existing.get("id") == item["id"]
        ]
        if len(matches) != 1:
            raise ValidationError(
                f"replace requires exactly one existing {collection} id: {item['id']}"
            )
        items[matches[0]] = item
        graph = load_json(paths.graph)
        edge = edge_index(graph).get(edge_id)
        if edge is None:
            raise ValidationError(f"unknown edge: {edge_id}")
        attached = edge.get("evidence", {}).get(category, [])
        if item["id"] not in attached:
            raise ValidationError(
                f"cannot replace detached {collection} id {item['id']} on edge {edge_id}"
            )
        validate_graph(graph)
        status_routes = payload if registry_path == paths.routes else load_json(paths.routes)
        status_json, status_md, _ = status_files(graph, status_routes)
        atomic_write_batch(
            {
                registry_path: canonical_bytes(payload),
                paths.generated_dir / "status.json": status_json,
                paths.generated_dir / "status.md": status_md,
                paths.graph: canonical_bytes(graph),
            },
            commit_last=paths.graph,
        )


def _print_gate_notes(report: Any) -> str | None:
    semantic_state = (
        "AUDIT"
        if any(
            note.startswith("semantic interface audit only:")
            for note in report.notes
        )
        else "OFF"
        if "semantic interface gate: off" in report.notes
        else None
    )
    for note in report.notes:
        prefix = (
            "AUDIT"
            if note.startswith("semantic interface audit only:")
            or note.startswith("unsealed semantic checks:")
            or note.startswith("semantic reference audit:")
            else "OFF"
            if note == "semantic interface gate: off"
            else "PASS"
        )
        print(f"{prefix}: {note}")
    return semantic_state


def _cmd_check(args: argparse.Namespace) -> int:
    paths = _project(args)
    if args.fresh and not args.run:
        raise ValidationError("proof-engine check --fresh requires --run")
    _run_component_gate_output_rebind_self_check()
    print("PASS: correction-owned gate-output rebind regression self-check")
    run_declaration_namespace_self_check()
    print("PASS: Lean declaration namespace regression self-check")
    run_decomposition_claim_overlap_self_check()
    print("PASS: decomposition claim overlap regression self-check")
    run_claim_scope_metadata_whitespace_self_check()
    print("PASS: claim-scope metadata whitespace regression self-check")
    run_claim_scope_index_reconciliation_self_check()
    print("PASS: claim-scope index reconciliation regression self-check")
    run_cached_formalization_target_self_check()
    print("PASS: cached focused-admission regression self-check")
    run_contract_error_expansion_promotion_self_check()
    run_confined_retirement_self_check()
    print("PASS: contract-error expansion promotion regression self-check")
    run_contract_correction_chain_self_check()
    print("PASS: same-owner correction-chain regression self-check")
    run_registry_lock_stale_ticket_replace_permission_self_check()
    print("PASS: registry stale-ticket permission regression self-check")
    run_claim_scoped_build_transaction_self_check()
    print("PASS: claim-scoped build transaction regression self-check")
    run_existing_producer_build_contract_self_check()
    print("PASS: existing-producer build contract regression self-check")
    run_exact_gate_reuse_self_check()
    print("PASS: exact Gate target reuse regression self-check")
    run_proof_closure_claim_mode_self_check()
    print("PASS: proof-closure claim-mode regression self-check")
    run_recipe_basis_component_source_self_check()
    print("PASS: recipe basis-component source regression self-check")
    run_atomicity_review_fail_closed_self_check()
    print("PASS: atomicity review fail-closed regression self-check")
    run_runtime_hotfix_milestone_scope_self_check()
    print("PASS: runtime hotfix milestone scope regression self-check")
    run_component_declaration_rebind_self_check()
    print("PASS: semantic component declaration rebind regression self-check")
    run_lean_work_next_frozen_root_self_check()
    print("PASS: Lean work-next frozen-root regression self-check")
    run_lean_next_reservation_self_check()
    print("PASS: Lean work-next reservation regression self-check")
    run_lean_claim_root_reachability_self_check()
    print("PASS: Lean claim live frozen-root reachability regression self-check")
    run_owner_continuity_self_check()
    print("PASS: same-owner correction continuity regression self-check")
    run_review_context_bundle_self_check()
    print("PASS: bounded review-context bundle regression self-check")
    run_inline_kernelization_review_self_check()
    print("PASS: inline composite review/kernelization regression self-check")
    run_kernel_corridor_window_self_check()
    print("PASS: bounded shareable kernel-corridor window regression self-check")
    run_lean_advisory_coverage_lock_free_self_check()
    print("PASS: lock-free advisory coverage regression self-check")
    run_focused_claim_admission_lock_free_self_check()
    print("PASS: lock-free focused claim admission regression self-check")
    run_agent_context_recommendation_self_check()
    print("PASS: recent-agent DAG context recommendation regression self-check")
    run_context_owner_routing_self_check()
    print("PASS: same-owner correction routing regression self-check")
    run_owner_claim_capacity_self_check()
    print("PASS: one-active-claim owner regression self-check")
    run_single_run_kernelization_self_check()
    print("PASS: single-run kernelization regression self-check")
    run_build_resource_self_check()
    print("PASS: independent 16GiB Lean process cap regression self-check")
    _run_lean_development_gate(paths)
    report = check_project(
        paths,
        run_checks=args.run,
        incremental_checks=args.run,
        fresh_checks=args.fresh,
        check_jobs=args.jobs,
    )
    semantic_state = _print_gate_notes(report)
    for receipt in report.checks_run:
        disposition = report.check_dispositions.get(receipt.check_id, "executed")
        print(
            f"PASS: check {receipt.check_id} "
            f"({disposition}, exit {receipt.exit_code})"
        )
    print(
        "proof-engine check: PASS"
        + (
            f" (semantic interface {semantic_state}; no semantic acceptance)"
            if semantic_state
            else ""
        )
    )
    return 0


def _cmd_status(args: argparse.Namespace) -> int:
    paths = _project(args)
    report = check_project(paths, run_checks=False)
    graph = report.graph
    payload = build_status(
        graph,
        routes=report.registries["routes"],
        gate_notes=report.notes,
    )
    if args.json:
        print(json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False))
    else:
        print(render_markdown(payload), end="")
    return 0


def _cmd_render(args: argparse.Namespace) -> int:
    paths = _project(args)
    report = check_project(paths, run_checks=False)
    graph = report.graph
    status_json, status_md, payload = status_files(
        graph,
        report.registries["routes"],
        report.notes,
        report.assurance,
    )
    atomic_write_batch(
        {
            paths.generated_dir / "status.json": status_json,
            paths.generated_dir / "status.md": status_md,
        }
    )
    print(
        f"rendered {paths.generated_dir}; target "
        + ("CLOSED" if payload["target_closed"] else "OPEN")
    )
    return 0


def _cmd_claim_add(args: argparse.Namespace) -> int:
    paths = _project(args)
    with registry_lock(paths.lock):
        graph = load_json(paths.graph)
        if any(item["id"] == args.claim_id for item in graph["claims"]):
            raise ValidationError(f"claim already exists: {args.claim_id}")
        graph["claims"].append(
            {
                "id": args.claim_id,
                "title": args.title,
                "kind": "intermediate",
                "semantic_profile": {
                    "object": args.object,
                    "scope": args.scope,
                    "normalization": args.normalization,
                },
            }
        )
        graph["claims"].sort(key=lambda item: item["id"])
        _write_graph(paths, graph)
    print(f"added claim {args.claim_id}")
    return 0


def _exhaustion_record(
    paths: ProjectPaths,
    *,
    scope: str,
    coverage_field: str,
    covered_ids: list[str],
    basis: str,
    reason: str,
    evidence: str,
    certified_at: str | None,
) -> dict[str, Any]:
    pinned = _pin(paths.root, evidence)
    require_nonempty_file(resolve_inside(paths.root, evidence, must_exist=True),
                          label="exhaustion evidence")
    timestamp = certified_at.strip() if isinstance(certified_at, str) else utc_now()
    try:
        parsed_timestamp = datetime.fromisoformat(timestamp.replace("Z", "+00:00"))
    except ValueError as exc:
        raise ValidationError(
            "exhaustion --certified-at must be an ISO-8601 timestamp"
        ) from exc
    if parsed_timestamp.tzinfo is None:
        raise ValidationError(
            "exhaustion --certified-at must include a UTC offset"
        )
    return {
        "schema_version": 1,
        "scope": scope,
        coverage_field: sorted(covered_ids),
        "basis": basis,
        "reason": reason,
        "evidence_path": pinned["path"],
        "evidence_sha256": pinned["sha256"],
        "certified_at": timestamp,
    }


def _attach_negative_assertion_manifest(
    paths: ProjectPaths,
    *,
    subject: dict[str, Any],
    manifest: str | None,
    label: str,
) -> None:
    """Attach and validate exact machine evidence before committing exhaustion."""

    required, allowed_modes = _assertion_evidence_policies(
        paths.config.get("policy", {})
    )["negative"]
    if manifest is None:
        if required:
            raise ValidationError(
                f"{label} requires --assertion-manifest under the default "
                "negative assertion policy"
            )
        return
    manifest_path = resolve_inside(paths.root, manifest, must_exist=True)
    payload = load_json_stable(manifest_path)
    if not isinstance(payload, dict):
        raise ValidationError(f"{label} assertion manifest must be a JSON object")
    subject["assertion_evidence"] = payload
    references_payload = load_json(paths.references)
    checks_payload = load_json(paths.checks)
    references = {
        row.get("id"): row
        for row in references_payload.get("references", [])
        if isinstance(row, dict) and isinstance(row.get("id"), str)
    }
    checks = {
        row.get("id"): row
        for row in checks_payload.get("checks", [])
        if isinstance(row, dict) and isinstance(row.get("id"), str)
    }
    reference_contracts = _verify_references(
        paths.root,
        references,
        paths.config.get("policy", {}),
    )
    _validate_assertion_evidence(
        paths.root,
        label=label,
        subject=subject,
        references=references,
        reference_contracts=reference_contracts,
        checks=checks,
        allowed_modes=allowed_modes,
    )


def _require_stable_exhaustion_timestamp(
    *, assertion_manifest: str | None, certified_at: str | None, label: str
) -> None:
    if assertion_manifest is not None and certified_at is None:
        raise ValidationError(
            f"{label} requires --certified-at when --assertion-manifest is used "
            "so the exact assertion subject can be prepared before mutation"
        )


def _cmd_claim_exhaust(args: argparse.Namespace) -> int:
    paths = _project(args)
    with registry_lock(paths.lock):
        _require_stable_exhaustion_timestamp(
            assertion_manifest=args.assertion_manifest,
            certified_at=args.certified_at,
            label=f"claim {args.claim_id} exhaustion",
        )
        graph = load_json(paths.graph)
        claim = claim_index(graph).get(args.claim_id)
        if claim is None:
            raise ValidationError(f"unknown claim: {args.claim_id}")
        if claim["kind"] == "root":
            raise ValidationError("root claims may not be exhausted")
        if args.claim_id in reachable_claims(graph):
            raise ValidationError(f"reachable claim {args.claim_id} may not be exhausted")
        incoming = [
            edge for edge in graph["edges"] if edge["output"] == args.claim_id
        ]
        if not incoming:
            raise ValidationError(f"claim {args.claim_id} has no incoming edges")
        live = [edge["id"] for edge in incoming if edge["status"] != "retired"]
        if live:
            raise ValidationError(
                "claim exhaustion requires every incoming edge to be retired: "
                + ", ".join(live)
            )
        claim["exhaustion"] = _exhaustion_record(
            paths,
            scope="claim-incoming-edges",
            coverage_field="covered_incoming_edge_ids",
            covered_ids=[edge["id"] for edge in incoming],
            basis=args.basis,
            reason=args.reason,
            evidence=args.evidence,
            certified_at=args.certified_at,
        )
        _attach_negative_assertion_manifest(
            paths,
            subject=claim["exhaustion"],
            manifest=args.assertion_manifest,
            label=f"claim {args.claim_id} exhaustion",
        )
        _write_graph(paths, graph)
    print(f"claim {args.claim_id}: exhausted")
    return 0


def _cmd_claim_assertion_declared(args: argparse.Namespace) -> int:
    """Bind a declared problem/hypothesis root to exact statement bytes."""

    paths = _project(args)
    statement = _pin(paths.root, args.statement)
    statement_path = resolve_inside(
        paths.root, statement["path"], must_exist=True
    )
    statement_text = read_statement_text(
        statement_path, label="declared root statement"
    )
    clause = args.clause.strip()
    if not clause or clause not in statement_text:
        raise ValidationError(
            "declared root clause must be nonblank and occur verbatim in the statement"
        )
    with registry_lock(paths.lock):
        graph = load_json(paths.graph)
        claim = claim_index(graph).get(args.claim_id)
        if claim is None or claim.get("kind") != "root":
            raise ValidationError(
                f"declared assertion requires a root claim: {args.claim_id}"
            )
        root_role = claim.get("root_role")
        if root_role not in {"declared-problem", "explicit-hypothesis"}:
            raise ValidationError(
                "declared assertion requires root_role declared-problem or "
                "explicit-hypothesis"
            )
        if "assertion_evidence" in claim and not args.replace:
            raise ValidationError(
                f"root claim {args.claim_id} already has assertion evidence; "
                "use --replace before it is consumed by an earned transition"
            )
        consumed_by_earned = any(
            edge.get("status") == "earned"
            and args.claim_id in edge.get("inputs", [])
            for edge in graph["edges"]
        )
        if consumed_by_earned:
            raise ValidationError(
                "an earned transition consumes this root; invalidate and "
                "re-transition before replacing its declaration"
            )
        claim["assertion_evidence"] = {
            "mode": "declared-input",
            "subject_sha256": assertion_subject_sha256(claim),
            "statement": statement,
            "declaration": {
                "clause": clause,
                "root_role": root_role,
            },
            "check_ids": [],
            "reference_ids": [],
        }
        _write_graph(paths, graph)
    print(f"bound declared root assertion {args.claim_id}")
    return 0


def _cmd_claim_reopen(args: argparse.Namespace) -> int:
    paths = _project(args)
    with registry_lock(paths.lock):
        graph = load_json(paths.graph)
        claim = claim_index(graph).get(args.claim_id)
        if claim is None:
            raise ValidationError(f"unknown claim: {args.claim_id}")
        if "exhaustion" not in claim:
            raise ValidationError(f"claim {args.claim_id} is not exhausted")
        del claim["exhaustion"]
        _write_graph(paths, graph)
    print(f"claim {args.claim_id}: open")
    return 0


def _cmd_edge_add(args: argparse.Namespace) -> int:
    paths = _project(args)
    with registry_lock(paths.lock):
        graph = load_json(paths.graph)
        claims = {item["id"] for item in graph["claims"]}
        if args.output not in claims or any(item not in claims for item in args.input):
            raise ValidationError("edge inputs and output must name existing claims")
        if any(item["id"] == args.edge_id for item in graph["edges"]):
            raise ValidationError(f"edge already exists: {args.edge_id}")
        output_claim = claim_index(graph)[args.output]
        if "exhaustion" in output_claim:
            raise ValidationError(
                f"output claim {args.output} is exhausted; reopen it before adding a branch"
            )
        workspace = f".proof-engine/workspaces/{args.edge_id}"
        graph["edges"].append(
            {
                "id": args.edge_id,
                "title": args.title,
                "inputs": args.input,
                "output": args.output,
                "status": "unclaimed",
                "owner": None,
                "acceptance": args.acceptance,
                "workspace": workspace,
                "taint": [],
                "evidence": {key: [] for key in sorted(EVIDENCE_CATEGORIES)},
            }
        )
        graph["edges"].sort(key=lambda item: item["id"])
        _write_graph(paths, graph)
        resolve_inside(paths.root, workspace).mkdir(parents=True, exist_ok=True)
    print(f"added edge {args.edge_id}")
    return 0


def _cmd_edge_correct(args: argparse.Namespace) -> int:
    """Correct one edge identity through an inventory-complete contract supersession."""

    paths = _project(args)
    requested_contract_ids = sorted(set(args.supersedes_definition_contract))
    if len(requested_contract_ids) != len(args.supersedes_definition_contract):
        raise ValidationError("superseded definition contract ids must be unique")
    with registry_lock(paths.lock):
        graph = load_json(paths.graph)
        edge = edge_index(graph).get(args.edge_id)
        if edge is None:
            raise ValidationError(f"unknown edge: {args.edge_id}")
        if edge.get("status") not in {"unclaimed", "active"}:
            raise ValidationError(
                f"edge correction requires unclaimed or active status, got {edge.get('status')}"
            )
        proposed = copy.deepcopy(edge)
        proposed["title"] = args.title
        proposed["acceptance"] = args.acceptance
        proposed["taint"] = []
        evidence = proposed.setdefault("evidence", {})
        evidence["references"] = []
        evidence["checks"] = sorted(set(args.check))
        evidence["routes"] = sorted(set(args.route))
        if len(evidence["checks"]) != len(args.check):
            raise ValidationError("edge correction check ids must be unique")
        if len(evidence["routes"]) != len(args.route):
            raise ValidationError("edge correction route ids must be unique")
        requirements = proposed.setdefault("requirements", {})
        requirements["references"] = False
        requirements["resources"] = False
        requirements["routes"] = True
        proposed.pop("assertion_evidence", None)

        check_rows = load_json(paths.checks).get("checks", [])
        known_checks = {
            row.get("id") for row in check_rows if isinstance(row, dict)
        }
        unknown_checks = sorted(set(evidence["checks"]) - known_checks)
        if unknown_checks:
            raise ValidationError(
                "edge correction references unknown checks: " + ", ".join(unknown_checks)
            )
        route_rows = load_json(paths.routes).get("routes", [])
        known_routes = {
            row.get("id"): row for row in route_rows if isinstance(row, dict)
        }
        unknown_routes = sorted(set(evidence["routes"]) - set(known_routes))
        if unknown_routes:
            raise ValidationError(
                "edge correction references unknown routes: " + ", ".join(unknown_routes)
            )
        wrong_edge_routes = sorted(
            route_id
            for route_id in evidence["routes"]
            if known_routes[route_id].get("edge_id") != args.edge_id
        )
        if wrong_edge_routes:
            raise ValidationError(
                "edge correction routes belong to another edge: "
                + ", ".join(wrong_edge_routes)
            )

        definition_payload = load_json(paths.definitions)
        definition_rows = definition_payload.get("definitions", [])
        contract_rows = definition_payload.get("contracts", [])
        if not isinstance(definition_rows, list) or not isinstance(contract_rows, list):
            raise ValidationError("definitions registry is malformed")
        definitions = {
            row.get("id"): row for row in definition_rows if isinstance(row, dict)
        }
        contracts = {
            row.get("id"): row for row in contract_rows if isinstance(row, dict)
        }
        correction_id = args.contract_correction_definition
        if correction_id not in definitions:
            raise ValidationError(
                f"unknown contract correction definition: {correction_id}"
            )
        replacement_sha = consumer_identity_sha256("edge", proposed)
        drifting_contract_ids = sorted(
            contract_id
            for contract_id, contract in contracts.items()
            if isinstance(contract_id, str)
            and isinstance(contract, dict)
            and isinstance(contract.get("consumer"), dict)
            and contract["consumer"].get("type") == "edge"
            and contract["consumer"].get("id") == args.edge_id
            and contract["consumer"].get("sha256") != replacement_sha
        )
        if requested_contract_ids != drifting_contract_ids:
            raise ValidationError(
                "edge contract correction must exactly enumerate every drifting "
                f"contract; expected={drifting_contract_ids}, got={requested_contract_ids}"
            )
        correction_closure = _dependency_closure(correction_id, definitions)
        records = []
        for contract_id in requested_contract_ids:
            contract = contracts[contract_id]
            inventory_id = contract.get("inventory_definition_id")
            if inventory_id not in correction_closure:
                raise ValidationError(
                    f"edge correction {correction_id} does not consume superseded "
                    f"inventory {inventory_id}"
                )
            records.append(
                {
                    "contract_id": contract_id,
                    "superseded_consumer_sha256": contract["consumer"]["sha256"],
                    "replacement_consumer_sha256": replacement_sha,
                    "correction_definition_id": correction_id,
                }
            )
        proposed["definition_contract_supersessions"] = records
        graph["edges"][graph["edges"].index(edge)] = proposed
        validate_graph(graph)
        routes_payload = load_json(paths.routes)
        status_json, status_md, _ = status_files(graph, routes_payload)
        atomic_write_batch(
            {
                paths.generated_dir / "status.json": status_json,
                paths.generated_dir / "status.md": status_md,
                paths.graph: canonical_bytes(graph),
            },
            commit_last=paths.graph,
        )
    print(f"corrected edge {args.edge_id} through {args.contract_correction_definition}")
    return 0


def _cmd_edge_assertion_machine(args: argparse.Namespace) -> int:
    """Attach a machine assertion only after every named check pins one manifest."""

    paths = _project(args)
    statement = _pin(paths.root, args.statement)
    binding_pin = _pin(paths.root, args.binding_manifest)
    binding_path = resolve_inside(paths.root, binding_pin["path"], must_exist=True)
    binding = load_json(binding_path)
    check_ids = sorted(set(args.check))
    reference_ids = sorted(set(args.reference))
    if len(check_ids) != len(args.check):
        raise ValidationError("machine assertion check ids must be unique")
    if len(reference_ids) != len(args.reference):
        raise ValidationError("machine assertion reference ids must be unique")
    reference_contract_pin = None
    if reference_ids:
        if args.reference_contract_manifest is None:
            raise ValidationError(
                "machine assertion with references requires a reference contract manifest"
            )
        reference_contract_pin = _pin(
            paths.root, args.reference_contract_manifest
        )
    elif args.reference_contract_manifest is not None:
        raise ValidationError(
            "machine assertion without references may not pin a reference contract manifest"
        )
    with registry_lock(paths.lock):
        graph = load_json(paths.graph)
        edge = edge_index(graph).get(args.edge_id)
        if edge is None:
            raise ValidationError(f"unknown edge: {args.edge_id}")
        existing_assertion = edge.get("assertion_evidence")
        if args.refresh:
            if (
                not isinstance(existing_assertion, dict)
                or existing_assertion.get("mode") != "machine"
            ):
                raise ValidationError(
                    "machine assertion refresh requires existing machine evidence"
                )
            allowed_statuses = {"unclaimed", "active", "candidate"}
        else:
            allowed_statuses = {"unclaimed", "active"}
        if edge.get("status") not in allowed_statuses:
            action = "refresh" if args.refresh else "attachment"
            raise ValidationError(
                f"machine assertion {action} is not allowed on edge status "
                f"{edge.get('status')}"
            )
        subject_sha = assertion_subject_sha256(_positive_edge_assertion_subject(edge))
        if not isinstance(binding, dict) or binding.get("schema_version") != 1:
            raise ValidationError("machine binding manifest schema_version must be 1")
        if binding.get("subject_sha256") != subject_sha:
            raise ValidationError("machine binding manifest binds another edge subject")
        if binding.get("statement") != statement:
            raise ValidationError("machine binding manifest does not pin the exact statement")
        if (
            binding.get("check_ids") != check_ids
            or binding.get("reference_ids") != reference_ids
        ):
            raise ValidationError(
                "machine binding manifest must cover the exact checks and references"
            )
        type_contract = binding.get("type_contract")
        if not isinstance(type_contract, dict):
            raise ValidationError("machine binding manifest has no type_contract")
        conclusion = type_contract.get("conclusion")
        statement_text = resolve_inside(
            paths.root, statement["path"], must_exist=True
        ).read_text(encoding="utf-8")
        if not isinstance(conclusion, str) or conclusion not in statement_text:
            raise ValidationError("machine assertion conclusion is absent from statement")
        check_payload = load_json(paths.checks)
        checks = {
            row.get("id"): row
            for row in check_payload.get("checks", [])
            if isinstance(row, dict)
        }
        unknown = sorted(set(check_ids) - set(checks))
        if unknown:
            raise ValidationError(
                "machine assertion references unknown checks: " + ", ".join(unknown)
            )
        required_pins = {
            (statement["path"], statement["sha256"]),
            (binding_pin["path"], binding_pin["sha256"]),
        }
        for check_id in check_ids:
            actual_pins = {
                (item.get("path"), item.get("sha256"))
                for item in checks[check_id].get("inputs", [])
                if isinstance(item, dict)
            }
            if not required_pins.issubset(actual_pins):
                raise ValidationError(
                    f"machine assertion pins are missing from check {check_id}"
                )
        edge["assertion_evidence"] = {
            "mode": "machine",
            "subject_sha256": subject_sha,
            "statement": statement,
            "machine_binding_manifest": binding_pin,
            "check_ids": check_ids,
            "reference_ids": reference_ids,
        }
        if reference_contract_pin is not None:
            edge["assertion_evidence"]["reference_contract_manifest"] = (
                reference_contract_pin
            )
        validate_graph(graph)
        routes_payload = load_json(paths.routes)
        status_json, status_md, _ = status_files(graph, routes_payload)
        atomic_write_batch(
            {
                paths.generated_dir / "status.json": status_json,
                paths.generated_dir / "status.md": status_md,
                paths.graph: canonical_bytes(graph),
            },
            commit_last=paths.graph,
        )
    print(
        f"{'refreshed' if args.refresh else 'attached'} machine assertion evidence "
        f"to edge {args.edge_id}"
    )
    return 0


def _cmd_edge_kernel_bind(args: argparse.Namespace) -> int:
    """Bind one candidate edge to its current exact Lean kernel producer."""

    paths = _project(args)
    with registry_lock(paths.lock):
        graph = load_json(paths.graph)
        edge = edge_index(graph).get(args.edge_id)
        if edge is None:
            raise ValidationError(f"unknown edge: {args.edge_id}")
        if edge.get("status") != "candidate":
            raise ValidationError("kernel binding requires candidate edge status")
        if "independent_review" in edge:
            raise ValidationError(
                "bind the kernel producer before independent review; the review "
                "must cover the final kernel_chain"
            )
        checks_payload = load_json(paths.checks)
        checks = {
            row.get("id"): row
            for row in checks_payload.get("checks", [])
            if isinstance(row, dict) and isinstance(row.get("id"), str)
        }
        edge["kernel_chain"] = kernel_composition_contract_for_edge(
            paths,
            graph=graph,
            edge=edge,
            checks=checks,
            entity_id=args.entity_id,
        )
        _write_graph(paths, graph)
    print(f"bound edge {args.edge_id} to kernel entity {args.entity_id}")
    return 0


def _cmd_edge_independent_review(args: argparse.Namespace) -> int:
    """Bind a substantive independent review to the exact candidate contract."""

    paths = _project(args)
    artifact = _pin(paths.root, args.artifact)
    artifact_path = resolve_inside(
        paths.root, artifact["path"], must_exist=True
    )
    require_binding_artifact(
        artifact_path,
        role="review",
        label=f"edge {args.edge_id} independent review artifact",
    )
    artifact_payload = load_json(artifact_path)
    if not isinstance(artifact_payload, dict):
        raise ValidationError("independent review artifact must be a JSON object")
    reviewer_id = args.reviewer_id.strip()
    if len(reviewer_id) < 5:
        raise ValidationError(
            "independent reviewer id must be a stable id of at least 5 characters"
        )
    with registry_lock(paths.lock):
        graph = load_json(paths.graph)
        edge = edge_index(graph).get(args.edge_id)
        if edge is None:
            raise ValidationError(f"unknown edge: {args.edge_id}")
        if edge.get("status") != "candidate":
            raise ValidationError(
                "independent edge review requires candidate status"
            )
        implementer_id = edge.get("candidate_implementer_id")
        if not isinstance(implementer_id, str) or len(implementer_id.strip()) < 5:
            raise ValidationError(
                "candidate edge has no stable implementer identity; reopen it and "
                "create the candidate through the current lifecycle command"
            )
        implementer_id = implementer_id.strip()
        if reviewer_id == implementer_id:
            raise ValidationError(
                "independent reviewer must differ from the candidate implementer"
            )
        contract_sha256 = edge_review_contract_sha256(edge)
        expected_artifact_fields = {
            "schema_version": 1,
            "edge_id": args.edge_id,
            "contract_sha256": contract_sha256,
            "implementer_id": implementer_id,
            "reviewer_id": reviewer_id,
            "verdict": INDEPENDENT_REVIEW_VERDICT,
        }
        if any(
            artifact_payload.get(field) != expected
            for field, expected in expected_artifact_fields.items()
        ):
            raise ValidationError(
                "independent review artifact does not bind the exact candidate "
                "contract, edge, identities, and verdict"
            )
        reviewed_at = artifact_payload.get("reviewed_at_utc")
        if not isinstance(reviewed_at, str) or not reviewed_at.strip():
            raise ValidationError(
                "independent review artifact has no reviewed_at_utc timestamp"
            )
        edge["independent_review"] = {
            "schema_version": 1,
            "reviewer_id": reviewer_id,
            "implementer_id": implementer_id,
            "reviewed_at_utc": reviewed_at.strip(),
            "verdict": INDEPENDENT_REVIEW_VERDICT,
            "contract_sha256": contract_sha256,
            "artifact": artifact,
        }
        validate_independent_edge_review(paths.root, edge)
        validate_graph(graph)
        _write_graph(paths, graph)
    print(
        f"attached independent review to edge {args.edge_id}: "
        f"reviewer={reviewer_id}"
    )
    return 0


def _edge_lifecycle(args: argparse.Namespace, action: str) -> int:
    paths = _project(args)
    transitions = {
        "activate": ({"unclaimed"}, "active"),
        "release": ({"active"}, "unclaimed"),
        "candidate": ({"active"}, "candidate"),
        "reopen": ({"candidate"}, "active"),
        "retire": ({"active", "candidate", "unclaimed"}, "retired"),
    }
    allowed, target = transitions[action]
    with registry_lock(paths.lock):
        graph = load_json(paths.graph)
        routes_payload = load_json(paths.routes)
        edge = edge_index(graph).get(args.edge_id)
        if edge is None:
            raise ValidationError(f"unknown edge: {args.edge_id}")
        if edge["status"] not in allowed:
            raise ValidationError(
                f"cannot {action} edge {args.edge_id} from {edge['status']}"
            )
        prior_owner = edge.get("owner")
        edge["status"] = target
        if target == "active":
            owner = getattr(args, "owner", None) or edge.get("owner")
            if not owner:
                raise ValidationError("active edge requires --owner")
            edge["owner"] = owner
        else:
            edge["owner"] = None
        if action == "retire":
            _require_stable_exhaustion_timestamp(
                assertion_manifest=args.assertion_manifest,
                certified_at=args.certified_at,
                label=f"edge {args.edge_id} exhaustion",
            )
            edge_routes = [
                route
                for route in routes_payload.get("routes", [])
                if route.get("edge_id") == args.edge_id
            ]
            if not edge_routes:
                raise ValidationError(
                    "edge retirement requires at least one registered failed route"
                )
            live_routes = [
                route["id"]
                for route in edge_routes
                if route.get("status") not in {"retired", "superseded"}
            ]
            if live_routes:
                raise ValidationError(
                    "edge retirement requires every registered route to be retired: "
                    + ", ".join(live_routes)
                )
            edge["retired_reason"] = args.reason
            edge["retired_at"] = utc_now()
            edge["exhaustion"] = _exhaustion_record(
                paths,
                scope="edge-routes",
                coverage_field="covered_route_ids",
                covered_ids=[route["id"] for route in edge_routes],
                basis=args.basis,
                reason=args.reason,
                evidence=args.evidence,
                certified_at=args.certified_at,
            )
            _attach_negative_assertion_manifest(
                paths,
                subject=edge["exhaustion"],
                manifest=args.assertion_manifest,
                label=f"edge {args.edge_id} exhaustion",
            )
        elif action == "candidate":
            if not isinstance(prior_owner, str) or len(prior_owner.strip()) < 5:
                raise ValidationError(
                    "candidate edge requires a stable active owner id of at least "
                    "5 characters"
                )
            edge["candidate_implementer_id"] = prior_owner.strip()
            edge.pop("independent_review", None)
            edge["candidate_at"] = utc_now()
            selected = set(_edge_routes(edge))
            for route in routes_payload.get("routes", []):
                if route.get("id") in selected and route.get("status") == "active":
                    route["status"] = "candidate"
        elif action == "reopen":
            reopened_at = utc_now()
            previous_candidate_at = edge.pop("candidate_at", None)
            previous_assertion = edge.pop("assertion_evidence", None)
            previous_review = edge.pop("independent_review", None)
            previous_implementer = edge.pop("candidate_implementer_id", None)
            previous_positive_evidence: dict[str, list[str]] = {}
            edge_evidence = edge.setdefault("evidence", {})
            for category in ("bindings", "checks", "references", "resources"):
                values = edge_evidence.get(category, [])
                if isinstance(values, list) and values:
                    previous_positive_evidence[category] = list(values)
                edge_evidence[category] = []
            invalidation = {
                "reopened_at": reopened_at,
                "reason": args.reason,
                "previous_candidate_at": previous_candidate_at,
                "previous_assertion_evidence": previous_assertion,
                "previous_independent_review": previous_review,
                "previous_candidate_implementer_id": previous_implementer,
                "previous_positive_evidence": previous_positive_evidence,
            }
            edge.setdefault("reopen_invalidations", []).append(invalidation)
            selected = set(_edge_routes(edge))
            for route in routes_payload.get("routes", []):
                if route.get("id") in selected and route.get("status") == "candidate":
                    route["status"] = "active"
                    previous_integrity = route.pop("analytic_integrity_manifest", None)
                    previous_route_assertion = route.pop("assertion_evidence", None)
                    route.setdefault("reopen_invalidations", []).append(
                        {
                            "reopened_at": reopened_at,
                            "reason": args.reason,
                            "previous_analytic_integrity_manifest": previous_integrity,
                            "previous_assertion_evidence": previous_route_assertion,
                        }
                    )
        elif action == "release":
            selected = set(_edge_routes(edge))
            for route in routes_payload.get("routes", []):
                if route.get("id") in selected and route.get("status") == "active":
                    route["status"] = "unclaimed"
            edge.get("evidence", {}).get("routes", []).clear()
        validate_graph(graph)
        status_json, status_md, _ = status_files(graph, routes_payload)
        atomic_write_batch(
            {
                paths.generated_dir / "status.json": status_json,
                paths.generated_dir / "status.md": status_md,
                paths.routes: canonical_bytes(routes_payload),
                paths.graph: canonical_bytes(graph),
            },
            commit_last=paths.graph,
        )
    print(f"edge {args.edge_id}: {target}")
    return 0


def _cmd_edge_evidence(args: argparse.Namespace) -> int:
    paths = _project(args)
    locations = {
        "references": (paths.references, "references"),
        "checks": (paths.checks, "checks"),
        "bindings": (paths.bindings, "bindings"),
        "strengths": (paths.strengths, "strengths"),
        "scopes": (paths.scopes, "scopes"),
        "resources": (paths.resources, "consumptions"),
        "routes": (paths.routes, "routes"),
    }
    registry_path, collection = locations[args.category]
    with registry_lock(paths.lock):
        registry = load_json(registry_path)
        item = next(
            (
                value
                for value in registry.get(collection, [])
                if isinstance(value, dict) and value.get("id") == args.evidence_id
            ),
            None,
        )
        if item is None:
            raise ValidationError(
                f"unknown {args.category} evidence id: {args.evidence_id}"
            )
        graph = load_json(paths.graph)
        edge = edge_index(graph).get(args.edge_id)
        if edge is None:
            raise ValidationError(f"unknown edge: {args.edge_id}")
        _attach(edge, args.category, args.evidence_id)
        if args.category == "references":
            edge["taint"] = sorted(
                set(edge.get("taint", [])) | set(item.get("declared_taint", []))
            )
        _write_graph(paths, graph)
    print(f"attached {args.category}:{args.evidence_id} to {args.edge_id}")
    return 0


def _cmd_edge_evidence_set(args: argparse.Namespace) -> int:
    """Replace one edge evidence category by an exact reviewed id set."""

    paths = _project(args)
    locations = {
        "references": (paths.references, "references"),
        "checks": (paths.checks, "checks"),
        "bindings": (paths.bindings, "bindings"),
        "strengths": (paths.strengths, "strengths"),
        "scopes": (paths.scopes, "scopes"),
        "resources": (paths.resources, "consumptions"),
        "routes": (paths.routes, "routes"),
    }
    registry_path, collection = locations[args.category]
    requested = sorted(set(args.evidence_id))
    if len(requested) != len(args.evidence_id):
        raise ValidationError("edge evidence ids must be unique")
    with registry_lock(paths.lock):
        registry = load_json(registry_path)
        known = {
            row.get("id"): row
            for row in registry.get(collection, [])
            if isinstance(row, dict)
        }
        unknown = sorted(set(requested) - set(known))
        if unknown:
            raise ValidationError(
                f"unknown {args.category} evidence ids: " + ", ".join(unknown)
            )
        graph = load_json(paths.graph)
        edge = edge_index(graph).get(args.edge_id)
        if edge is None:
            raise ValidationError(f"unknown edge: {args.edge_id}")
        edge.setdefault("evidence", {})[args.category] = requested
        if args.category == "references":
            edge["taint"] = sorted(
                {
                    taint
                    for reference_id in requested
                    for taint in known[reference_id].get("declared_taint", [])
                }
            )
        _write_graph(paths, graph)
    print(
        f"set edge {args.edge_id} {args.category} evidence: "
        + ", ".join(requested)
    )
    return 0


def _cmd_attribution_set(args: argparse.Namespace) -> int:
    paths = _project(args)
    attribution_path = resolve_inside(paths.root, args.file, must_exist=True)
    attribution = load_json(attribution_path)
    validate_attribution(attribution, f"{args.subject_type} {args.subject_id}")
    with registry_lock(paths.lock):
        graph = load_json(paths.graph)
        subjects = (
            claim_index(graph) if args.subject_type == "claim" else edge_index(graph)
        )
        subject = subjects.get(args.subject_id)
        if subject is None:
            raise ValidationError(
                f"unknown {args.subject_type}: {args.subject_id}"
            )
        subject["attribution"] = attribution
        _write_graph(paths, graph)
    print(f"set attribution for {args.subject_type} {args.subject_id}")
    return 0


def _cmd_reference_pin(args: argparse.Namespace) -> int:
    paths = _project(args)
    path = resolve_inside(paths.root, args.path, must_exist=True)
    anchors = [
        {"text": text, "min_count": 1, "max_count": 1}
        for text in args.anchor
    ]
    if anchors:
        try:
            source_text = path.read_text(encoding="utf-8")
        except UnicodeDecodeError as exc:
            raise ValidationError(
                "binary reference snapshots cannot carry text anchors; "
                "pin the PDF without --anchor and put the exact source "
                "extract in the reference contract or a checker input"
            ) from exc
        for number, anchor in enumerate(anchors):
            count = source_text.count(anchor["text"])
            if count != 1:
                raise ValidationError(
                    f"reference anchor {number} occurs {count} times at pin; "
                    "expected exactly once"
                )
    item = {
        "id": args.reference_id,
        "kind": args.kind,
        "path": project_relative(paths.root, path),
        "sha256": sha256_file(path),
        "locator": args.locator,
        "declared_taint": sorted(set(args.taint)),
        "anchors": anchors,
    }
    if args.contract is not None:
        item["contract"] = _pin(paths.root, args.contract)
    _append_item(paths, paths.references, "references", item, edge_id=args.edge, category="references")
    print(f"pinned reference {args.reference_id}")
    return 0


def _cmd_reference_refresh(args: argparse.Namespace) -> int:
    """Repin corrected bytes without changing a reference's semantic metadata."""

    paths = _project(args)
    reason = args.reason.strip()
    if not reason:
        raise ValidationError("reference refresh reason must be non-empty")
    with registry_lock(paths.lock):
        payload = load_json(paths.references)
        rows = payload.get("references") if isinstance(payload, dict) else None
        if not isinstance(rows, list):
            raise ValidationError("reference registry is malformed")
        matches = [
            row
            for row in rows
            if isinstance(row, dict) and row.get("id") == args.reference_id
        ]
        if len(matches) != 1:
            raise ValidationError(
                f"expected exactly one pinned reference {args.reference_id}, "
                f"found {len(matches)}"
            )
        item = matches[0]
        raw_path = item.get("path")
        if not isinstance(raw_path, str) or not raw_path:
            raise ValidationError(f"reference {args.reference_id} has no pinned path")
        path = resolve_inside(paths.root, raw_path, must_exist=True)

        anchors = item.get("anchors", [])
        if not isinstance(anchors, list):
            raise ValidationError(f"reference {args.reference_id} anchors are malformed")
        if anchors:
            try:
                source_text = path.read_text(encoding="utf-8")
            except UnicodeDecodeError as exc:
                raise ValidationError(
                    f"reference {args.reference_id} has text anchors but is not UTF-8"
                ) from exc
            for number, anchor in enumerate(anchors, start=1):
                if not isinstance(anchor, dict):
                    raise ValidationError(
                        f"reference {args.reference_id} anchor {number} is malformed"
                    )
                text = anchor.get("text")
                minimum = anchor.get("min_count")
                maximum = anchor.get("max_count")
                if (
                    not isinstance(text, str)
                    or not text
                    or not isinstance(minimum, int)
                    or not isinstance(maximum, int)
                    or minimum < 0
                    or maximum < minimum
                ):
                    raise ValidationError(
                        f"reference {args.reference_id} anchor {number} is malformed"
                    )
                count = source_text.count(text)
                if not minimum <= count <= maximum:
                    raise ValidationError(
                        f"reference {args.reference_id} anchor {number} count {count} "
                        f"is outside [{minimum},{maximum}]"
                    )

        old_digest = item.get("sha256")
        new_digest = sha256_file(path)
        changes = []
        if old_digest != new_digest:
            changes.append(
                {
                    "field": "source",
                    "path": project_relative(paths.root, path),
                    "old_sha256": old_digest,
                    "new_sha256": new_digest,
                }
            )
            item["sha256"] = new_digest
        contract_pin = item.get("contract")
        if contract_pin is not None:
            if not isinstance(contract_pin, dict) or not isinstance(
                contract_pin.get("path"), str
            ):
                raise ValidationError(
                    f"reference {args.reference_id} contract pin is malformed"
                )
            contract_path = resolve_inside(
                paths.root, contract_pin["path"], must_exist=True
            )
            contract_digest = sha256_file(contract_path)
            if contract_pin.get("sha256") != contract_digest:
                changes.append(
                    {
                        "field": "contract",
                        "path": project_relative(paths.root, contract_path),
                        "old_sha256": contract_pin.get("sha256"),
                        "new_sha256": contract_digest,
                    }
                )
                contract_pin["sha256"] = contract_digest
        changed = bool(changes)
        if changed:
            history = item.setdefault("refresh_history", [])
            if not isinstance(history, list):
                raise ValidationError(
                    f"reference {args.reference_id} refresh_history is malformed"
                )
            history.append(
                {
                    "refreshed_at": utc_now(),
                    "reason": reason,
                    "changes": changes,
                }
            )
            atomic_write_batch({paths.references: canonical_bytes(payload)})
    print(
        f"{'refreshed' if changed else 'kept'} reference {args.reference_id}: "
        f"{project_relative(paths.root, path)}"
    )
    return 0


def _definition_seal_bytes(
    *, kind: str, item_id: str, identity_sha256: str, sealed_at: str
) -> bytes:
    return canonical_bytes(
        {
            "schema_version": 1,
            "kind": kind,
            "id": item_id,
            "identity_sha256": identity_sha256,
            "sealed_at": sealed_at,
            "immutable_rule": (
                "This identity is append-only. Proof Engine provides no refresh or "
                "replace operation; a changed mathematical definition requires a new id."
            ),
        }
    )


def _definition_seal_path(paths: ProjectPaths, kind: str, item_id: str, digest: str) -> Path:
    safe = re.sub(r"[^A-Za-z0-9_.-]+", "-", item_id).strip("-") or "definition"
    folder = (
        "definition-contract-seals"
        if kind == "definition-contract-seal"
        else "definition-seals"
    )
    return paths.transitions_dir / folder / f"{safe}-{digest[:16]}.json"


def _cmd_definition_import(args: argparse.Namespace) -> int:
    """Atomically append immutable definitions and complete consumer contracts."""

    paths = _project(args)
    manifest_path = resolve_inside(paths.root, args.manifest, must_exist=True)
    manifest = load_json(manifest_path)
    if not isinstance(manifest, dict) or manifest.get("schema_version") not in {1, 2}:
        raise ValidationError("definition import manifest schema_version must be 1 or 2")
    manifest_schema = int(manifest["schema_version"])
    raw_definitions = manifest.get("definitions")
    raw_contracts = manifest.get("contracts")
    if not isinstance(raw_definitions, list) or not isinstance(raw_contracts, list):
        raise ValidationError("definition import manifest definitions/contracts must be arrays")

    with registry_lock(paths.lock):
        payload = load_json(paths.definitions)
        if not isinstance(payload, dict) or payload.get("schema_version") != 1:
            raise ValidationError("definitions registry schema_version must be 1")
        rows = payload.get("definitions")
        contracts = payload.get("contracts")
        if not isinstance(rows, list) or not isinstance(contracts, list):
            raise ValidationError("definitions registry is malformed")
        existing_definition_ids = {
            row.get("id") for row in rows if isinstance(row, dict)
        }
        existing_contract_ids = {
            row.get("id") for row in contracts if isinstance(row, dict)
        }
        incoming_definition_ids = [
            row.get("id") for row in raw_definitions if isinstance(row, dict)
        ]
        incoming_contract_ids = [
            row.get("id") for row in raw_contracts if isinstance(row, dict)
        ]
        if len(incoming_definition_ids) != len(raw_definitions) or any(
            not isinstance(item, str) or not item for item in incoming_definition_ids
        ):
            raise ValidationError("definition import contains a row without an id")
        if len(incoming_contract_ids) != len(raw_contracts) or any(
            not isinstance(item, str) or not item for item in incoming_contract_ids
        ):
            raise ValidationError("definition import contains a contract without an id")
        if incoming_definition_ids != sorted(set(incoming_definition_ids)):
            raise ValidationError("imported definition ids must be sorted and unique")
        if incoming_contract_ids != sorted(set(incoming_contract_ids)):
            raise ValidationError("imported definition contract ids must be sorted and unique")
        duplicate_definitions = sorted(
            set(incoming_definition_ids) & existing_definition_ids
        )
        duplicate_contracts = sorted(set(incoming_contract_ids) & existing_contract_ids)
        if duplicate_definitions or duplicate_contracts:
            raise ValidationError(
                "immutable definition import refuses existing ids; definitions="
                f"{duplicate_definitions}, contracts={duplicate_contracts}"
            )

        sealed_at = utc_now()
        writes: dict[Path, bytes] = {}
        new_rows: list[dict[str, Any]] = []
        for raw in raw_definitions:
            assert isinstance(raw, dict)
            allowed_definition_fields = (
                DEFINITION_IMPORT_FIELDS
                if manifest_schema == 2
                else DEFINITION_IDENTITY_FIELDS
            )
            unexpected = sorted(set(raw) - set(allowed_definition_fields))
            if unexpected:
                raise ValidationError(
                    f"definition {raw.get('id')} import has non-identity keys: "
                    + ", ".join(unexpected)
                )
            if manifest_schema == 2 and raw.get("claim_guard") is None:
                raise ValidationError(
                    f"definition {raw.get('id')} v2 import has no claim_guard"
                )
            row = {field: raw.get(field) for field in DEFINITION_IDENTITY_FIELDS}
            if manifest_schema == 2:
                row["claim_guard"] = raw.get("claim_guard")
            row["sealed_at"] = sealed_at
            _validate_definition_content(paths.root, row)
            identity = definition_identity_sha256(row)
            row["identity_sha256"] = identity
            seal_path = _definition_seal_path(
                paths, "definition-seal", row["id"], identity
            )
            if seal_path.exists():
                raise ValidationError(
                    f"immutable definition seal already exists: {seal_path}"
                )
            seal_bytes = _definition_seal_bytes(
                kind="definition-seal",
                item_id=row["id"],
                identity_sha256=identity,
                sealed_at=sealed_at,
            )
            row["seal"] = {
                "path": project_relative(paths.root, seal_path),
                "sha256": sha256_bytes(seal_bytes),
            }
            writes[seal_path] = seal_bytes
            new_rows.append(row)

        definition_index = {
            row["id"]: row for row in [*rows, *new_rows] if isinstance(row, dict)
        }
        _validate_definition_graph(definition_index)

        graph = load_json(paths.graph)
        route_payload = load_json(paths.routes)
        reference_payload = load_json(paths.references)
        check_payload = load_json(paths.checks)
        consumers = _consumer_registries(
            graph=graph,
            routes={row["id"]: row for row in route_payload.get("routes", [])},
            references={
                row["id"]: row for row in reference_payload.get("references", [])
            },
            checks={row["id"]: row for row in check_payload.get("checks", [])},
        )
        _validate_definition_claim_guards(
            paths.root,
            definition_index,
            references=consumers["reference"],
            checks=consumers["check"],
            require_output_bindings=False,
            definition_ids=set(incoming_definition_ids),
        )
        new_contracts: list[dict[str, Any]] = []
        for raw in raw_contracts:
            assert isinstance(raw, dict)
            allowed = {
                "id",
                "consumer_type",
                "consumer_id",
                "inventory_definition_id",
                "usages",
            }
            unexpected = sorted(set(raw) - allowed)
            if unexpected:
                raise ValidationError(
                    f"definition contract {raw.get('id')} import has unexpected keys: "
                    + ", ".join(unexpected)
                )
            consumer_type = raw.get("consumer_type")
            consumer_id = raw.get("consumer_id")
            if not isinstance(consumer_type, str) or not isinstance(consumer_id, str):
                raise ValidationError(
                    f"definition contract {raw.get('id')} has malformed consumer"
                )
            current = consumers.get(consumer_type, {}).get(consumer_id)
            if current is None:
                raise ValidationError(
                    f"definition contract {raw.get('id')} has unknown consumer "
                    f"{consumer_type}:{consumer_id}"
                )
            inventory_id = raw.get("inventory_definition_id")
            if not isinstance(inventory_id, str) or inventory_id not in definition_index:
                raise ValidationError(
                    f"definition contract {raw.get('id')} has unknown inventory"
                )
            definition_ids = sorted(_dependency_closure(inventory_id, definition_index))
            row = {
                "id": raw["id"],
                "consumer": {
                    "type": consumer_type,
                    "id": consumer_id,
                    "sha256": consumer_identity_sha256(consumer_type, current),
                },
                "inventory_definition_id": inventory_id,
                "definition_ids": definition_ids,
                "usages": raw.get("usages"),
                "coverage": CONTRACT_COVERAGE,
                "sealed_at": sealed_at,
            }
            _validate_contract_content(
                row, definitions=definition_index, consumers=consumers
            )
            identity = contract_identity_sha256(row)
            row["identity_sha256"] = identity
            seal_path = _definition_seal_path(
                paths, "definition-contract-seal", row["id"], identity
            )
            if seal_path.exists():
                raise ValidationError(
                    f"immutable definition contract seal already exists: {seal_path}"
                )
            seal_bytes = _definition_seal_bytes(
                kind="definition-contract-seal",
                item_id=row["id"],
                identity_sha256=identity,
                sealed_at=sealed_at,
            )
            row["seal"] = {
                "path": project_relative(paths.root, seal_path),
                "sha256": sha256_bytes(seal_bytes),
            }
            writes[seal_path] = seal_bytes
            new_contracts.append(row)

        rows.extend(new_rows)
        rows.sort(key=lambda row: row["id"])
        contracts.extend(new_contracts)
        contracts.sort(key=lambda row: row["id"])
        writes[paths.definitions] = canonical_bytes(payload)
        atomic_write_batch(writes, commit_last=paths.definitions)
    print(
        "imported immutable definition surface: "
        f"{len(new_rows)} definitions, {len(new_contracts)} consumer contracts"
    )
    return 0


def _cmd_definition_list(args: argparse.Namespace) -> int:
    paths = _project(args)
    payload = load_json(paths.definitions)
    if args.json:
        print(json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False))
        return 0
    print(
        f"definitions={len(payload.get('definitions', []))} "
        f"contracts={len(payload.get('contracts', []))}"
    )
    for row in payload.get("definitions", []):
        print(
            f"{row['id']} {row['namespace']}::{row['symbol']} "
            f"[{row['kind']}] {row['identity_sha256']}"
        )
    return 0


def _cmd_check_register(args: argparse.Namespace) -> int:
    paths = _project(args)
    command = list(args.command)
    if command and command[0] == "--":
        command.pop(0)
    if not command:
        raise ValidationError("check register requires a command after --")
    inputs = []
    for raw in args.input:
        path = resolve_inside(paths.root, raw, must_exist=True)
        inputs.append(
            {
                "path": project_relative(paths.root, path),
                "sha256": sha256_file(path),
                "forbidden_tokens": args.forbidden_token,
            }
        )
    sat_manifest = None
    if args.kind == "sat":
        if args.sat_manifest is None:
            raise ValidationError("SAT check register requires --sat-manifest")
        sat_manifest = _pin(paths.root, args.sat_manifest)
        if not any(
            value["path"] == sat_manifest["path"]
            and value["sha256"] == sat_manifest["sha256"]
            for value in inputs
        ):
            inputs.append({**sat_manifest, "forbidden_tokens": []})
    elif args.sat_manifest is not None:
        raise ValidationError("--sat-manifest is valid only for --kind sat")
    semantic_manifest = None
    if args.semantic_interface_manifest is not None:
        if args.kind not in {"formalization", "sat"}:
            raise ValidationError(
                "--semantic-interface-manifest is valid only for formalization or sat"
            )
        semantic_manifest = _pin(paths.root, args.semantic_interface_manifest)
    elif args.kind == "sat":
        semantic_manifest = sat_manifest
    if semantic_manifest is not None and not any(
        value["path"] == semantic_manifest["path"]
        and value["sha256"] == semantic_manifest["sha256"]
        for value in inputs
    ):
        inputs.append({**semantic_manifest, "forbidden_tokens": []})
    analytic_object_contract = None
    if args.analytic_object_contract is not None:
        analytic_object_contract = _pin(paths.root, args.analytic_object_contract)
        if not any(
            value["path"] == analytic_object_contract["path"]
            and value["sha256"] == analytic_object_contract["sha256"]
            for value in inputs
        ):
            inputs.append({**analytic_object_contract, "forbidden_tokens": []})
    item = {
        "id": args.check_id,
        "kind": args.kind,
        "command": command,
        "cwd": args.cwd,
        "timeout_seconds": args.timeout,
        "required_exit_code": 0,
        "required_stdout_regex": args.required_stdout_regex,
        "assumptions": args.assumption,
        "inputs": inputs,
    }
    superseded_contract_ids = sorted(set(args.supersedes_definition_contract))
    if len(superseded_contract_ids) != len(args.supersedes_definition_contract):
        raise ValidationError("superseded definition contract ids must be unique")
    if bool(superseded_contract_ids) != bool(args.contract_correction_definition):
        raise ValidationError(
            "contract supersession requires both --supersedes-definition-contract "
            "and --contract-correction-definition"
        )
    if superseded_contract_ids and not args.replace:
        raise ValidationError("definition contracts may be superseded only on --replace")
    if superseded_contract_ids:
        definition_payload = load_json(paths.definitions)
        definition_rows = definition_payload.get("definitions", [])
        contract_rows = definition_payload.get("contracts", [])
        if not isinstance(definition_rows, list) or not isinstance(contract_rows, list):
            raise ValidationError("definitions registry is malformed")
        definitions = {
            row.get("id"): row for row in definition_rows if isinstance(row, dict)
        }
        contracts = {
            row.get("id"): row for row in contract_rows if isinstance(row, dict)
        }
        correction_id = args.contract_correction_definition
        if correction_id not in definitions:
            raise ValidationError(
                f"unknown contract correction definition: {correction_id}"
            )
        replacement_sha = consumer_identity_sha256("check", item)
        drifting_contract_ids = sorted(
            contract_id
            for contract_id, contract in contracts.items()
            if isinstance(contract_id, str)
            and isinstance(contract, dict)
            and isinstance(contract.get("consumer"), dict)
            and contract["consumer"].get("type") == "check"
            and contract["consumer"].get("id") == args.check_id
            and contract["consumer"].get("sha256") != replacement_sha
        )
        if superseded_contract_ids != drifting_contract_ids:
            raise ValidationError(
                "contract supersession must exactly enumerate every drifting contract; "
                f"expected={drifting_contract_ids}, got={superseded_contract_ids}"
            )
        correction_closure = _dependency_closure(correction_id, definitions)
        records = []
        for contract_id in superseded_contract_ids:
            contract = contracts.get(contract_id)
            if not isinstance(contract, dict):
                raise ValidationError(f"unknown definition contract: {contract_id}")
            inventory_id = contract.get("inventory_definition_id")
            if inventory_id not in correction_closure:
                raise ValidationError(
                    f"contract correction {correction_id} does not consume "
                    f"superseded inventory {inventory_id}"
                )
            records.append(
                {
                    "contract_id": contract_id,
                    "superseded_consumer_sha256": contract["consumer"]["sha256"],
                    "replacement_consumer_sha256": replacement_sha,
                    "correction_definition_id": correction_id,
                }
            )
        item["definition_contract_supersessions"] = records
    if sat_manifest is not None:
        item["sat_manifest"] = sat_manifest
    if semantic_manifest is not None:
        item["semantic_interface_manifest"] = semantic_manifest
    if analytic_object_contract is not None:
        item["analytic_object_contract"] = analytic_object_contract
    if args.replace:
        _replace_item(
            paths,
            paths.checks,
            "checks",
            item,
            edge_id=args.edge,
            category="checks",
        )
        print(f"replaced check {args.check_id}")
    else:
        _append_item(paths, paths.checks, "checks", item, edge_id=args.edge, category="checks")
        print(f"registered check {args.check_id}")
    return 0


def _cmd_check_refresh(args: argparse.Namespace) -> int:
    """Refresh the pinned bytes of an existing check without redefining it."""

    paths = _project(args)
    with registry_lock(paths.lock):
        payload = load_json(paths.checks)
        rows = payload.get("checks") if isinstance(payload, dict) else None
        if not isinstance(rows, list):
            raise ValidationError("check registry is malformed")
        matches = [
            row for row in rows
            if isinstance(row, dict) and row.get("id") == args.check_id
        ]
        if len(matches) != 1:
            raise ValidationError(
                f"expected exactly one registered check {args.check_id}, found {len(matches)}"
            )
        item = matches[0]
        inputs = item.get("inputs")
        if not isinstance(inputs, list) or not inputs:
            raise ValidationError(f"check {args.check_id} has no pinned inputs")
        changed: list[str] = []
        for input_item in inputs:
            if not isinstance(input_item, dict):
                raise ValidationError(f"check {args.check_id} has a malformed input")
            raw_path = input_item.get("path")
            if not isinstance(raw_path, str) or not raw_path:
                raise ValidationError(f"check {args.check_id} input lacks a path")
            path = resolve_inside(paths.root, raw_path, must_exist=True)
            digest = sha256_file(path)
            if input_item.get("sha256") != digest:
                input_item["sha256"] = digest
                changed.append(project_relative(paths.root, path))
        sat_manifest = item.get("sat_manifest")
        if isinstance(sat_manifest, dict):
            manifest_path = sat_manifest.get("path")
            if isinstance(manifest_path, str) and manifest_path:
                path = resolve_inside(paths.root, manifest_path, must_exist=True)
                digest = sha256_file(path)
                if sat_manifest.get("sha256") != digest:
                    sat_manifest["sha256"] = digest
                    relative = project_relative(paths.root, path)
                    if relative not in changed:
                        changed.append(relative)
        semantic_manifest = item.get("semantic_interface_manifest")
        if isinstance(semantic_manifest, dict):
            manifest_path = semantic_manifest.get("path")
            if isinstance(manifest_path, str) and manifest_path:
                path = resolve_inside(paths.root, manifest_path, must_exist=True)
                digest = sha256_file(path)
                if semantic_manifest.get("sha256") != digest:
                    semantic_manifest["sha256"] = digest
                    relative = project_relative(paths.root, path)
                    if relative not in changed:
                        changed.append(relative)
        analytic_object_contract = item.get("analytic_object_contract")
        if isinstance(analytic_object_contract, dict):
            manifest_path = analytic_object_contract.get("path")
            if isinstance(manifest_path, str) and manifest_path:
                path = resolve_inside(paths.root, manifest_path, must_exist=True)
                digest = sha256_file(path)
                if analytic_object_contract.get("sha256") != digest:
                    analytic_object_contract["sha256"] = digest
                    relative = project_relative(paths.root, path)
                    if relative not in changed:
                        changed.append(relative)
        if changed:
            atomic_write_batch({paths.checks: canonical_bytes(payload)})
    print(
        f"{'refreshed' if changed else 'kept'} check {args.check_id}: "
        f"{len(changed)} pinned inputs changed"
        + ("; " + ", ".join(changed) if changed else "")
    )
    return 0


def _cmd_check_pin_input(args: argparse.Namespace) -> int:
    """Append one exact input pin without changing the checker consumer identity."""

    paths = _project(args)
    pin = _pin(paths.root, args.input)
    with registry_lock(paths.lock):
        payload = load_json(paths.checks)
        rows = payload.get("checks") if isinstance(payload, dict) else None
        if not isinstance(rows, list):
            raise ValidationError("check registry is malformed")
        matches = [
            row for row in rows
            if isinstance(row, dict) and row.get("id") == args.check_id
        ]
        if len(matches) != 1:
            raise ValidationError(
                f"expected exactly one registered check {args.check_id}, found {len(matches)}"
            )
        item = matches[0]
        inputs = item.get("inputs")
        if not isinstance(inputs, list):
            raise ValidationError(f"check {args.check_id} inputs are malformed")
        same_path = [
            value
            for value in inputs
            if isinstance(value, dict) and value.get("path") == pin["path"]
        ]
        if same_path:
            if len(same_path) != 1 or same_path[0].get("sha256") != pin["sha256"]:
                raise ValidationError(
                    f"check {args.check_id} already pins different bytes at {pin['path']}"
                )
            print(f"kept input pin on check {args.check_id}: {pin['path']}")
            return 0
        inputs.append({**pin, "forbidden_tokens": []})
        inputs.sort(key=lambda value: str(value.get("path", "")))
        atomic_write_batch({paths.checks: canonical_bytes(payload)})
    print(f"pinned input on check {args.check_id}: {pin['path']}")
    return 0


def _cmd_check_set_analytic_outputs(args: argparse.Namespace) -> int:
    """Bind a checker to exact immutable analytic output definitions."""

    paths = _project(args)
    requested = sorted(set(args.definition_id))
    if not requested:
        raise ValidationError("checker analytic outputs require at least one definition id")
    if len(requested) != len(args.definition_id):
        raise ValidationError("checker analytic output definition ids must be unique")
    with registry_lock(paths.lock):
        definition_payload = load_json(paths.definitions)
        definition_rows = definition_payload.get("definitions")
        if not isinstance(definition_rows, list):
            raise ValidationError("definitions registry is malformed")
        known = {
            row.get("id")
            for row in definition_rows
            if isinstance(row, dict) and isinstance(row.get("id"), str)
        }
        unknown = sorted(set(requested) - known)
        if unknown:
            raise ValidationError(
                "checker analytic outputs reference unknown immutable definitions: "
                + ", ".join(unknown)
            )

        payload = load_json(paths.checks)
        rows = payload.get("checks") if isinstance(payload, dict) else None
        if not isinstance(rows, list):
            raise ValidationError("check registry is malformed")
        matches = [
            row
            for row in rows
            if isinstance(row, dict) and row.get("id") == args.check_id
        ]
        if len(matches) != 1:
            raise ValidationError(
                f"expected exactly one registered check {args.check_id}, found {len(matches)}"
            )
        matches[0]["analytic_output_definition_ids"] = requested
        matches[0]["analytic_output_evidence_scope"] = args.evidence_scope
        atomic_write_batch({paths.checks: canonical_bytes(payload)})
    print(
        f"bound check {args.check_id} to {len(requested)} immutable analytic outputs "
        f"with {args.evidence_scope} evidence scope"
    )
    return 0


def _cmd_check_set_analytic_object_contract(args: argparse.Namespace) -> int:
    """Attach one already pinned exact analytic-object contract to a checker."""

    paths = _project(args)
    pin = _pin(paths.root, args.manifest)
    with registry_lock(paths.lock):
        payload = load_json(paths.checks)
        rows = payload.get("checks") if isinstance(payload, dict) else None
        if not isinstance(rows, list):
            raise ValidationError("check registry is malformed")
        matches = [
            row
            for row in rows
            if isinstance(row, dict) and row.get("id") == args.check_id
        ]
        if len(matches) != 1:
            raise ValidationError(
                f"expected exactly one registered check {args.check_id}, found {len(matches)}"
            )
        item = matches[0]
        inputs = item.get("inputs")
        if not isinstance(inputs, list):
            raise ValidationError(f"check {args.check_id} inputs are malformed")
        matching_inputs = [
            value
            for value in inputs
            if isinstance(value, dict)
            and value.get("path") == pin["path"]
            and value.get("sha256") == pin["sha256"]
        ]
        if len(matching_inputs) != 1:
            raise ValidationError(
                f"check {args.check_id} must pin the exact analytic object contract "
                f"as an input before attachment: {pin['path']}"
            )
        existing = item.get("analytic_object_contract")
        if existing is not None and existing != pin:
            raise ValidationError(
                f"check {args.check_id} already has a different analytic object contract"
            )
        item["analytic_object_contract"] = pin
        atomic_write_batch({paths.checks: canonical_bytes(payload)})
    print(f"attached analytic object contract to check {args.check_id}: {pin['path']}")
    return 0


def _pin(path_root: Path, raw: str) -> dict[str, str]:
    path = resolve_inside(path_root, raw, must_exist=True)
    return {"path": project_relative(path_root, path), "sha256": sha256_file(path)}


def _pin_semantic(path_root: Path, raw: str, *, role: str = "evidence") -> dict[str, str]:
    path = resolve_inside(path_root, raw, must_exist=True)
    require_binding_artifact(path, role=role, label=f"{role} evidence")
    return _pin(path_root, raw)


def _cmd_binding_add(args: argparse.Namespace) -> int:
    paths = _project(args)
    graph = load_json(paths.graph)
    edge = edge_index(graph).get(args.edge)
    if edge is None:
        raise ValidationError(f"unknown edge: {args.edge}")
    require_source = bool(paths.config.get("policy", {}).get("require_binding_source", False))
    if require_source and args.source is None:
        raise ValidationError("this project requires binding --source")
    item = {
        "id": args.binding_id,
        "edge_id": args.edge,
        "claim_id": edge["output"],
        "object": _pin_semantic(paths.root, args.object, role="object"),
        "statement": _pin_semantic(paths.root, args.statement, role="statement"),
        "reference_ids": args.reference,
        "check_ids": args.check,
        "notes": args.notes,
    }
    if args.source is not None:
        item["source"] = _pin_semantic(paths.root, args.source, role="source")
    if args.reference_contract_manifest is not None:
        item["reference_contract_manifest"] = _pin(
            paths.root, args.reference_contract_manifest
        )
    _append_item(paths, paths.bindings, "bindings", item, edge_id=args.edge, category="bindings")
    print(f"registered binding {args.binding_id}")
    return 0


def _cmd_binding_refresh(args: argparse.Namespace) -> int:
    """Repin corrected binding artifacts without changing its semantic ids."""

    paths = _project(args)
    reason = args.reason.strip()
    if not reason:
        raise ValidationError("binding refresh reason must be non-empty")
    with registry_lock(paths.lock):
        payload = load_json(paths.bindings)
        rows = payload.get("bindings") if isinstance(payload, dict) else None
        if not isinstance(rows, list):
            raise ValidationError("binding registry is malformed")
        matches = [
            row for row in rows
            if isinstance(row, dict) and row.get("id") == args.binding_id
        ]
        if len(matches) != 1:
            raise ValidationError(
                f"expected exactly one binding {args.binding_id}, found {len(matches)}"
            )
        item = matches[0]
        changed = []
        for field in ("object", "statement", "source", "reference_contract_manifest"):
            pin = item.get(field)
            if pin is None:
                continue
            if not isinstance(pin, dict) or not isinstance(pin.get("path"), str):
                raise ValidationError(f"binding {args.binding_id}.{field} is malformed")
            path = resolve_inside(paths.root, pin["path"], must_exist=True)
            require_binding_artifact(path, role=field, label=f"binding {args.binding_id}.{field}")
            digest = sha256_file(path)
            if pin.get("sha256") != digest:
                changed.append(
                    {
                        "field": field,
                        "path": project_relative(paths.root, path),
                        "old_sha256": pin.get("sha256"),
                        "new_sha256": digest,
                    }
                )
                pin["sha256"] = digest
        if changed:
            history = item.setdefault("refresh_history", [])
            if not isinstance(history, list):
                raise ValidationError(
                    f"binding {args.binding_id}.refresh_history is malformed"
                )
            history.append(
                {"refreshed_at": utc_now(), "reason": reason, "changes": changed}
            )
            atomic_write_batch({paths.bindings: canonical_bytes(payload)})
    print(f"refreshed binding {args.binding_id}: {len(changed)} pinned artifacts changed")
    return 0


def _cmd_binding_add_check(args: argparse.Namespace) -> int:
    """Add one registered checker to a binding's exact coverage set."""

    paths = _project(args)
    with registry_lock(paths.lock):
        check_rows = load_json(paths.checks).get("checks", [])
        known_checks = {
            row.get("id") for row in check_rows if isinstance(row, dict)
        }
        if args.check_id not in known_checks:
            raise ValidationError(f"unknown check: {args.check_id}")
        payload = load_json(paths.bindings)
        rows = payload.get("bindings") if isinstance(payload, dict) else None
        if not isinstance(rows, list):
            raise ValidationError("binding registry is malformed")
        matches = [
            row for row in rows
            if isinstance(row, dict) and row.get("id") == args.binding_id
        ]
        if len(matches) != 1:
            raise ValidationError(
                f"expected exactly one binding {args.binding_id}, found {len(matches)}"
            )
        check_ids = matches[0].get("check_ids")
        if not isinstance(check_ids, list):
            raise ValidationError(f"binding {args.binding_id}.check_ids is malformed")
        if args.check_id in check_ids:
            print(f"kept binding check {args.binding_id}: {args.check_id}")
            return 0
        check_ids.append(args.check_id)
        check_ids.sort()
        atomic_write_batch({paths.bindings: canonical_bytes(payload)})
    print(f"added binding check {args.binding_id}: {args.check_id}")
    return 0


def _cmd_strength_add(args: argparse.Namespace) -> int:
    paths = _project(args)
    graph = load_json(paths.graph)
    edge = edge_index(graph).get(args.edge)
    if edge is None:
        raise ValidationError(f"unknown edge: {args.edge}")
    evidence = _pin_semantic(paths.root, args.evidence)
    item = {
        "id": args.strength_id,
        "edge_id": args.edge,
        "input_claim_ids": edge["inputs"],
        "output_claim_id": edge["output"],
        "input_claim_sha256s": {
            claim_id: assertion_subject_sha256(
                next(item for item in graph["claims"] if item["id"] == claim_id)
            )
            for claim_id in edge["inputs"]
        },
        "output_claim_sha256": assertion_subject_sha256(
            next(item for item in graph["claims"] if item["id"] == edge["output"])
        ),
        "mode": args.mode,
        "evidence_path": evidence["path"],
        "evidence_sha256": evidence["sha256"],
    }
    _append_item(paths, paths.strengths, "strengths", item, edge_id=args.edge, category="strengths")
    print(f"registered strength implication {args.strength_id}")
    return 0


def _cmd_strength_refresh(args: argparse.Namespace) -> int:
    """Repin corrected strength evidence without changing the implication."""

    paths = _project(args)
    reason = args.reason.strip()
    if not reason:
        raise ValidationError("strength refresh reason must be non-empty")
    with registry_lock(paths.lock):
        payload = load_json(paths.strengths)
        rows = payload.get("strengths") if isinstance(payload, dict) else None
        if not isinstance(rows, list):
            raise ValidationError("strength registry is malformed")
        matches = [
            row for row in rows
            if isinstance(row, dict) and row.get("id") == args.strength_id
        ]
        if len(matches) != 1:
            raise ValidationError(
                f"expected exactly one strength {args.strength_id}, "
                f"found {len(matches)}"
            )
        item = matches[0]
        raw_path = item.get("evidence_path")
        if not isinstance(raw_path, str) or not raw_path:
            raise ValidationError(
                f"strength {args.strength_id} has no evidence path"
            )
        path = resolve_inside(paths.root, raw_path, must_exist=True)
        require_nonempty_file(path, label="corrected semantic evidence")
        digest = sha256_file(path)
        old_digest = item.get("evidence_sha256")
        changed = []
        if old_digest != digest:
            changed.append(
                {
                    "field": "evidence",
                    "path": project_relative(paths.root, path),
                    "old_sha256": old_digest,
                    "new_sha256": digest,
                }
            )
            item["evidence_sha256"] = digest
        if changed:
            history = item.setdefault("refresh_history", [])
            if not isinstance(history, list):
                raise ValidationError(
                    f"strength {args.strength_id}.refresh_history is malformed"
                )
            history.append(
                {"refreshed_at": utc_now(), "reason": reason, "changes": changed}
            )
            atomic_write_batch({paths.strengths: canonical_bytes(payload)})
    print(
        f"refreshed strength {args.strength_id}: "
        f"{len(changed)} pinned artifacts changed"
    )
    return 0


def _cmd_scope_approve(args: argparse.Namespace) -> int:
    paths = _project(args)
    graph = load_json(paths.graph)
    edge = edge_index(graph).get(args.edge)
    if edge is None:
        raise ValidationError(f"unknown edge: {args.edge}")
    direct = edge["output"] == graph["target_claim_id"]
    classification = args.classification or ("direct-target" if direct else "supporting")
    evidence = _pin_semantic(paths.root, args.evidence)
    item = {
        "id": args.scope_id,
        "edge_id": args.edge,
        "classification": classification,
        "acceptance_sha256": sha256_bytes(edge["acceptance"].encode("utf-8")),
        "output_claim_sha256": assertion_subject_sha256(
            next(item for item in graph["claims"] if item["id"] == edge["output"])
        ),
        "allow_direct_target": bool(args.allow_direct_target),
        "target_preserved": True,
        "surrogate_substitution": False,
        # Retained as a legacy descriptive field.  Difficulty is not an
        # acceptance criterion; a valid stronger intermediate lemma may be
        # harder than its parent while preserving the exact target route.
        "harder_than_parent": False,
        "evidence_path": evidence["path"],
        "evidence_sha256": evidence["sha256"],
        "reviewer": args.reviewer,
    }
    _append_item(paths, paths.scopes, "scopes", item, edge_id=args.edge, category="scopes")
    print(f"approved scope review {args.scope_id}")
    return 0


def _cmd_scope_refresh(args: argparse.Namespace) -> int:
    """Repin scope evidence and explicitly accept a corrected edge identity."""

    paths = _project(args)
    reason = args.reason.strip()
    if not reason:
        raise ValidationError("scope refresh reason must be non-empty")
    with registry_lock(paths.lock):
        payload = load_json(paths.scopes)
        rows = payload.get("scopes") if isinstance(payload, dict) else None
        if not isinstance(rows, list):
            raise ValidationError("scope registry is malformed")
        matches = [
            row for row in rows
            if isinstance(row, dict) and row.get("id") == args.scope_id
        ]
        if len(matches) != 1:
            raise ValidationError(
                f"expected exactly one scope {args.scope_id}, found {len(matches)}"
            )
        item = matches[0]
        changed = []
        if args.accept_edge_correction:
            graph = load_json(paths.graph)
            edge = edge_index(graph).get(item.get("edge_id"))
            if edge is None:
                raise ValidationError(
                    f"scope {args.scope_id} names an unknown edge"
                )
            supersessions = edge.get("definition_contract_supersessions", [])
            if not isinstance(supersessions, list) or not supersessions:
                raise ValidationError(
                    f"scope {args.scope_id} may rebind only to an edge with an "
                    "explicit definition-contract supersession"
                )
            acceptance_sha = sha256_bytes(edge["acceptance"].encode("utf-8"))
            old_acceptance_sha = item.get("acceptance_sha256")
            if old_acceptance_sha != acceptance_sha:
                changed.append(
                    {
                        "field": "edge_acceptance",
                        "old_sha256": old_acceptance_sha,
                        "new_sha256": acceptance_sha,
                    }
                )
                item["acceptance_sha256"] = acceptance_sha
            output_claim = next(
                claim for claim in graph["claims"] if claim["id"] == edge["output"]
            )
            output_sha = assertion_subject_sha256(output_claim)
            old_output_sha = item.get("output_claim_sha256")
            if old_output_sha != output_sha:
                changed.append(
                    {
                        "field": "output_claim",
                        "old_sha256": old_output_sha,
                        "new_sha256": output_sha,
                    }
                )
                item["output_claim_sha256"] = output_sha
        raw_path = item.get("evidence_path")
        if not isinstance(raw_path, str) or not raw_path:
            raise ValidationError(f"scope {args.scope_id} has no evidence path")
        path = resolve_inside(paths.root, raw_path, must_exist=True)
        require_nonempty_file(path, label="corrected semantic evidence")
        digest = sha256_file(path)
        old_digest = item.get("evidence_sha256")
        if old_digest != digest:
            changed.append(
                {
                    "field": "evidence",
                    "path": project_relative(paths.root, path),
                    "old_sha256": old_digest,
                    "new_sha256": digest,
                }
            )
            item["evidence_sha256"] = digest
        if changed:
            history = item.setdefault("refresh_history", [])
            if not isinstance(history, list):
                raise ValidationError(
                    f"scope {args.scope_id}.refresh_history is malformed"
                )
            history.append(
                {"refreshed_at": utc_now(), "reason": reason, "changes": changed}
            )
            atomic_write_batch({paths.scopes: canonical_bytes(payload)})
    print(
        f"refreshed scope {args.scope_id}: "
        f"{len(changed)} pinned artifacts changed"
    )
    return 0


def _cmd_resource_add(args: argparse.Namespace) -> int:
    paths = _project(args)
    item = {"id": args.resource_id, "kind": args.kind, "capacity": args.capacity}
    _append_item(paths, paths.resources, "resources", item)
    print(f"registered resource {args.resource_id}")
    return 0


def _cmd_resource_consume(args: argparse.Namespace) -> int:
    paths = _project(args)
    evidence = _pin_semantic(paths.root, args.evidence)
    item = {
        "id": args.consumption_id,
        "edge_id": args.edge,
        "resource_id": args.resource,
        "amount": args.amount,
        "unique_key": args.unique_key,
        "evidence_path": evidence["path"],
        "evidence_sha256": evidence["sha256"],
    }
    _append_item(paths, paths.resources, "consumptions", item, edge_id=args.edge, category="resources")
    print(f"registered consumption {args.consumption_id}")
    return 0


def _cmd_route_register(args: argparse.Namespace) -> int:
    paths = _project(args)
    graph = load_json(paths.graph)
    edge = edge_index(graph).get(args.edge)
    if edge is None:
        raise ValidationError(f"unknown edge: {args.edge}")
    if edge["status"] == "retired":
        raise ValidationError(
            f"edge {args.edge} is exhausted; create a sibling edge or reopen it"
        )
    predecessors = sorted(set(args.predecessor))
    if args.lineage_kind == "root" and predecessors:
        raise ValidationError("root routes cannot declare predecessors")
    if args.lineage_kind != "root" and not predecessors:
        raise ValidationError("non-root routes require at least one --predecessor")
    if args.lineage_kind == "merge" and len(predecessors) < 2:
        raise ValidationError("merge routes require at least two predecessors")
    known_routes = {
        item["id"]: item
        for item in load_json(paths.routes).get("routes", [])
        if isinstance(item, dict) and isinstance(item.get("id"), str)
    }
    for predecessor_id in predecessors:
        predecessor = known_routes.get(predecessor_id)
        if predecessor is None:
            raise ValidationError(f"unknown predecessor route: {predecessor_id}")
        if predecessor.get("edge_id") != args.edge:
            raise ValidationError(
                f"predecessor route {predecessor_id} belongs to another edge"
            )
    evidence = _pin_semantic(paths.root, args.evidence)
    item = {
        "id": args.route_id,
        "edge_id": args.edge,
        "status": args.status,
        "lineage_kind": args.lineage_kind,
        "predecessor_route_ids": predecessors,
        "fingerprint": {
            "object": args.object,
            "transform": args.transform,
            "interface": args.interface,
            "failure": args.failure,
        },
        "reason": args.reason,
        "evidence_path": evidence["path"],
        "evidence_sha256": evidence["sha256"],
    }
    if args.status in {"retired", "superseded"} and not args.reason.strip():
        raise ValidationError("retired or superseded routes require --reason")
    positive_attachment = args.status not in {"unclaimed", "retired", "superseded"}
    _append_item(
        paths,
        paths.routes,
        "routes",
        item,
        edge_id=args.edge if positive_attachment else None,
        category="routes" if positive_attachment else None,
    )
    print(f"registered route {args.route_id}")
    return 0


def _cmd_route_retire(args: argparse.Namespace) -> int:
    paths = _project(args)
    with registry_lock(paths.lock):
        routes_payload = load_json(paths.routes)
        route = next(
            (
                item
                for item in routes_payload.get("routes", [])
                if item.get("id") == args.route_id
            ),
            None,
        )
        if route is None:
            raise ValidationError(f"unknown route: {args.route_id}")
        if route.get("status") not in {"unclaimed", "active", "candidate"}:
            raise ValidationError(
                f"cannot retire route {args.route_id} from {route.get('status')}"
            )
        graph = load_json(paths.graph)
        edge = edge_index(graph)[route["edge_id"]]
        if edge["status"] == "earned":
            raise ValidationError("an earned route cannot be retired as a failed attempt")
        pinned = _pin(paths.root, args.evidence)
        require_nonempty_file(resolve_inside(paths.root, args.evidence, must_exist=True),
                              label="route retirement evidence")
        route["status"] = "retired"
        route["reason"] = args.reason
        route["evidence_path"] = pinned["path"]
        route["evidence_sha256"] = pinned["sha256"]
        route["retired_at"] = utc_now()
        old_assertion = route.pop("assertion_evidence", None)
        if isinstance(old_assertion, dict):
            route["retirement_invalidated_assertion_evidence"] = {
                "invalidated_at": route["retired_at"],
                "reason": (
                    "route polarity changed from positive/unclaimed to retired; "
                    "positive assertion evidence cannot attest the retirement reason"
                ),
                "previous": old_assertion,
            }
        attached_routes = edge.get("evidence", {}).get("routes", [])
        if isinstance(attached_routes, list) and args.route_id in attached_routes:
            attached_routes.remove(args.route_id)
        if edge["status"] in {"active", "candidate"}:
            edge["status"] = "unclaimed"
            edge["owner"] = None
            edge.pop("candidate_at", None)
        validate_graph(graph)
        status_json, status_md, _ = status_files(graph, routes_payload)
        atomic_write_batch(
            {
                paths.generated_dir / "status.json": status_json,
                paths.generated_dir / "status.md": status_md,
                paths.routes: canonical_bytes(routes_payload),
                paths.graph: canonical_bytes(graph),
            },
            commit_last=paths.graph,
        )
    print(f"route {args.route_id}: retired; edge {route['edge_id']} remains open")
    return 0


def _cmd_route_attest_retirement(args: argparse.Namespace) -> int:
    """Attach reviewed negative evidence to an already retired route."""

    paths = _project(args)
    reviewer = args.reviewer.strip()
    scope = args.scope.strip()
    if not reviewer or not scope:
        raise ValidationError("retirement attestation reviewer and scope must be non-empty")
    with registry_lock(paths.lock):
        payload = load_json(paths.routes)
        rows = payload.get("routes") if isinstance(payload, dict) else None
        if not isinstance(rows, list):
            raise ValidationError("route registry is malformed")
        matches = [
            row
            for row in rows
            if isinstance(row, dict) and row.get("id") == args.route_id
        ]
        if len(matches) != 1:
            raise ValidationError(
                f"expected exactly one route {args.route_id}, found {len(matches)}"
            )
        route = matches[0]
        if route.get("status") not in {"retired", "superseded"}:
            raise ValidationError(
                f"route {args.route_id} is not retired or superseded"
            )
        existing = route.get("assertion_evidence")
        if existing is not None and not args.replace:
            raise ValidationError(
                f"route {args.route_id} already has assertion evidence; use --replace"
            )
        raw_path = route.get("evidence_path")
        expected = route.get("evidence_sha256")
        if not isinstance(raw_path, str) or not raw_path:
            raise ValidationError(f"route {args.route_id} has no retirement evidence path")
        path = resolve_inside(paths.root, raw_path, must_exist=True)
        digest = sha256_file(path)
        if expected != digest:
            raise ValidationError(
                f"route {args.route_id} retirement evidence hash is stale"
            )
        read_statement_text(path, label="retirement assertion statement")
        pin = {"path": project_relative(paths.root, path), "sha256": digest}
        route["assertion_evidence"] = {
            "mode": "reviewed-artifact",
            "subject_sha256": assertion_subject_sha256(route),
            "statement": pin,
            "artifacts": [pin],
            "check_ids": [],
            "reference_ids": [],
            "review": {
                "reviewed_at": utc_now(),
                "reviewer": reviewer,
                "scope": scope,
                "verdict": "supports-exact-assertion",
            },
        }
        atomic_write_batch({paths.routes: canonical_bytes(payload)})
    print(f"attested retirement evidence for route {args.route_id}")
    return 0


def _cmd_route_refresh(args: argparse.Namespace) -> int:
    """Repin route evidence bytes without changing the route fingerprint."""

    paths = _project(args)
    reason = args.reason.strip()
    if not reason:
        raise ValidationError("route refresh reason must be non-empty")
    with registry_lock(paths.lock):
        routes_payload = load_json(paths.routes)
        routes = routes_payload.get("routes") if isinstance(routes_payload, dict) else None
        if not isinstance(routes, list):
            raise ValidationError("route registry is malformed")
        matches = [
            item
            for item in routes
            if isinstance(item, dict) and item.get("id") == args.route_id
        ]
        if len(matches) != 1:
            raise ValidationError(
                f"expected exactly one route {args.route_id}, found {len(matches)}"
            )
        route = matches[0]
        if route.get("status") == "earned":
            raise ValidationError("earned route evidence cannot be refreshed")
        raw_path = route.get("evidence_path")
        if not isinstance(raw_path, str) or not raw_path:
            raise ValidationError(f"route {args.route_id} has no pinned evidence path")
        path = resolve_inside(paths.root, raw_path, must_exist=True)
        assertion = route.get("assertion_evidence")
        require_nonempty_file(path, label="route evidence")
        statement = assertion.get("statement") if isinstance(assertion, dict) else None
        if isinstance(statement, dict) and statement.get("path") == raw_path:
            read_statement_text(path, label="route assertion statement")
        old_digest = route.get("evidence_sha256")
        new_digest = sha256_file(path)
        changed = old_digest != new_digest
        if changed:
            route["evidence_sha256"] = new_digest
            if isinstance(assertion, dict):
                artifacts = assertion.get("artifacts", [])
                if not isinstance(artifacts, list):
                    raise ValidationError(
                        f"route {args.route_id} assertion artifacts are malformed"
                    )
                for artifact in artifacts:
                    if not isinstance(artifact, dict):
                        raise ValidationError(
                            f"route {args.route_id} assertion artifact is malformed"
                        )
                    if artifact.get("path") == raw_path:
                        artifact["sha256"] = new_digest
                statement = assertion.get("statement")
                if isinstance(statement, dict) and statement.get("path") == raw_path:
                    statement["sha256"] = new_digest
        subject_rebound = False
        if isinstance(assertion, dict):
            expected_subject = assertion_subject_sha256(route)
            if assertion.get("subject_sha256") != expected_subject:
                assertion["subject_sha256"] = expected_subject
                subject_rebound = True
        refreshed = changed or subject_rebound
        if refreshed:
            history = route.setdefault("refresh_history", [])
            if not isinstance(history, list):
                raise ValidationError(
                    f"route {args.route_id} refresh_history is malformed"
                )
            history.append(
                {
                    "refreshed_at": utc_now(),
                    "reason": reason,
                    "path": project_relative(paths.root, path),
                    "old_sha256": old_digest,
                    "new_sha256": new_digest,
                    "assertion_subject_rebound": subject_rebound,
                }
            )
            graph = load_json(paths.graph)
            validate_graph(graph)
            status_json, status_md, _ = status_files(graph, routes_payload)
            atomic_write_batch(
                {
                    paths.generated_dir / "status.json": status_json,
                    paths.generated_dir / "status.md": status_md,
                    paths.routes: canonical_bytes(routes_payload),
                },
                commit_last=paths.routes,
            )
    print(
        f"{'refreshed' if refreshed else 'kept'} route {args.route_id}: "
        f"{project_relative(paths.root, path)}"
    )
    return 0


def _cmd_route_set_analytic_integrity(args: argparse.Namespace) -> int:
    """Pin the fail-closed analytic object/principal/normalizer ledger."""

    paths = _project(args)
    manifest_path = resolve_inside(paths.root, args.manifest, must_exist=True)
    manifest = load_json(manifest_path)
    if not isinstance(manifest, dict) or manifest.get("schema_version") != 1:
        raise ValidationError("analytic integrity manifest schema_version must be 1")
    if manifest.get("route_id") != args.route_id:
        raise ValidationError("analytic integrity manifest route_id mismatch")
    pin = _pin(paths.root, manifest_path)
    with registry_lock(paths.lock):
        routes_payload = load_json(paths.routes)
        routes = routes_payload.get("routes") if isinstance(routes_payload, dict) else None
        if not isinstance(routes, list):
            raise ValidationError("route registry is malformed")
        matches = [
            item
            for item in routes
            if isinstance(item, dict) and item.get("id") == args.route_id
        ]
        if len(matches) != 1:
            raise ValidationError(
                f"expected exactly one route {args.route_id}, found {len(matches)}"
            )
        route = matches[0]
        route["analytic_integrity_manifest"] = {
            "path": pin["path"],
            "sha256": pin["sha256"],
        }
        graph = load_json(paths.graph)
        validate_graph(graph)
        status_json, status_md, _ = status_files(graph, routes_payload)
        atomic_write_batch(
            {
                paths.generated_dir / "status.json": status_json,
                paths.generated_dir / "status.md": status_md,
                paths.routes: canonical_bytes(routes_payload),
            },
            commit_last=paths.routes,
        )
    print(f"route {args.route_id}: pinned analytic integrity manifest {pin['path']}")
    return 0


def _cmd_route_activate(args: argparse.Namespace) -> int:
    paths = _project(args)
    with registry_lock(paths.lock):
        routes_payload = load_json(paths.routes)
        route = next(
            (
                item
                for item in routes_payload.get("routes", [])
                if item.get("id") == args.route_id
            ),
            None,
        )
        if route is None or route.get("status") != "unclaimed":
            raise ValidationError(f"route {args.route_id} is not unclaimed")
        graph = load_json(paths.graph)
        edge = edge_index(graph)[route["edge_id"]]
        if edge["status"] != "unclaimed":
            raise ValidationError(
                f"edge {edge['id']} must be unclaimed before selecting a route"
            )
        route["status"] = "active"
        edge["status"] = "active"
        edge["owner"] = args.owner
        _attach(edge, "routes", args.route_id)
        validate_graph(graph)
        status_json, status_md, _ = status_files(graph, routes_payload)
        atomic_write_batch(
            {
                paths.generated_dir / "status.json": status_json,
                paths.generated_dir / "status.md": status_md,
                paths.routes: canonical_bytes(routes_payload),
                paths.graph: canonical_bytes(graph),
            },
            commit_last=paths.graph,
        )
    print(f"route {args.route_id}: active on edge {route['edge_id']}")
    return 0


def _cmd_route_release(args: argparse.Namespace) -> int:
    paths = _project(args)
    with registry_lock(paths.lock):
        routes_payload = load_json(paths.routes)
        route = next(
            (
                item
                for item in routes_payload.get("routes", [])
                if item.get("id") == args.route_id
            ),
            None,
        )
        if route is None or route.get("status") != "active":
            raise ValidationError(f"route {args.route_id} is not active")
        graph = load_json(paths.graph)
        edge = edge_index(graph)[route["edge_id"]]
        if edge["status"] != "active":
            raise ValidationError(f"edge {edge['id']} is not active")
        route["status"] = "unclaimed"
        edge["status"] = "unclaimed"
        edge["owner"] = None
        attached = edge.get("evidence", {}).get("routes", [])
        if isinstance(attached, list) and args.route_id in attached:
            attached.remove(args.route_id)
        validate_graph(graph)
        status_json, status_md, _ = status_files(graph, routes_payload)
        atomic_write_batch(
            {
                paths.generated_dir / "status.json": status_json,
                paths.generated_dir / "status.md": status_md,
                paths.routes: canonical_bytes(routes_payload),
                paths.graph: canonical_bytes(graph),
            },
            commit_last=paths.graph,
        )
    print(f"route {args.route_id}: unclaimed; edge {route['edge_id']} released")
    return 0


def _cmd_transition_prepare(args: argparse.Namespace) -> int:
    path = prepare_transition(_project(args), args.edge_id, args.output)
    print(path)
    return 0


def _cmd_transition_apply(args: argparse.Namespace) -> int:
    path = apply_transition(_project(args), args.manifest)
    print(f"earned transition committed: {path}")
    return 0


def _cmd_transition_invalidate(args: argparse.Namespace) -> int:
    path = invalidate_transition(
        _project(args),
        args.edge_id,
        evidence_path=args.evidence,
        reason=args.reason,
        owner=args.owner,
        correction_definition_id=args.correction_definition,
    )
    print(f"earned transition invalidated: {path}")
    return 0


def _cmd_update(args: argparse.Namespace) -> int:
    paths = _project(args)
    ref = update_from_github(paths.root, args.ref)
    print(f"proof-engine runtime updated to {ref}")
    return 0


def _cmd_build(args: argparse.Namespace) -> int:
    paths = _project(args)
    latest = require_latest_release(paths.root)
    print(f"PASS: latest-release gate matched {latest}")
    report = check_project(
        paths,
        run_checks=True,
        incremental_checks=True,
        fresh_checks=args.fresh,
        check_jobs=args.jobs,
    )
    semantic_state = _print_gate_notes(report)
    for receipt in report.checks_run:
        disposition = report.check_dispositions.get(receipt.check_id, "executed")
        print(
            f"PASS: check {receipt.check_id} "
            f"({disposition}, exit {receipt.exit_code})"
        )
    document_count, receipts = run_project_build(paths)
    print(f"PASS: documentation gate passed: {document_count} required documents")
    for receipt in receipts:
        print(f"PASS: build step {receipt.step_id} ({receipt.exit_code})")
    print(
        "proof-engine build: PASS"
        + (
            f" (semantic interface {semantic_state}; no semantic acceptance)"
            if semantic_state
            else ""
        )
    )
    return 0


def _run_lean_development_gate(paths: ProjectPaths, *, staged_only: bool = False) -> None:
    if not (paths.engine_dir / "lean.json").is_file():
        return
    report = scan_lean_graph(paths, staged_only=staged_only)
    write_lean_graph(paths, report)
    for warning in report.warnings:
        print(f"WARN: {warning}")
    if report.errors:
        raise ValidationError("Lean development graph failed:\n- " + "\n- ".join(report.errors))
    mode = "staged" if staged_only else "working-tree"
    print(f"PASS: Lean development graph ({mode})")


def _cmd_lean_init(args: argparse.Namespace) -> int:
    paths = _project(args)
    report = initialize_lean_graph(
        paths,
        lean_root=args.lean_root,
        git_root=args.git_root,
        include_globs=args.include,
        root_modules=args.root_module,
        gate_name_regex=args.gate_name_regex,
        install_hook=args.install_hook,
    )
    print(
        "initialized Lean development graph: "
        f"{report.payload['summary']['module_count']} modules, "
        f"{report.payload['summary']['gate_count']} gates"
    )
    return 0


def _cached_lean_declarations(
    paths: ProjectPaths, declaration_names: set[str]
) -> dict[str, dict[str, Any]]:
    config = _load_config(paths)
    def current_matches() -> dict[str, list[dict[str, Any]]]:
        if not config.parse_cache_path.is_file():
            return {name: [] for name in declaration_names}
        cache = load_json(config.parse_cache_path)
        if (
            not isinstance(cache, dict)
            or cache.get("schema_version") != LEAN_PARSE_CACHE_SCHEMA_VERSION
        ):
            return {name: [] for name in declaration_names}
        rows = cache.get("sources", {}) if isinstance(cache, dict) else {}
        matches: dict[str, list[dict[str, Any]]] = {
            declaration_name: [] for declaration_name in declaration_names
        }
        if not isinstance(rows, dict):
            return matches
        for source_path, source in rows.items():
            if not isinstance(source_path, str) or not isinstance(source, dict):
                continue
            declarations = source.get("declarations", [])
            if not isinstance(declarations, list):
                continue
            requested = [
                declaration
                for declaration in declarations
                if isinstance(declaration, dict)
                and declaration.get("name") in matches
            ]
            if not requested:
                continue
            # The parser cache is content-addressed.  A matching name is usable
            # only while its exact source file still has the cached digest.
            # This lets component registration avoid a whole-repository scan
            # without ever accepting a stale declaration signature.
            try:
                source_file = resolve_inside(paths.root, source_path, must_exist=True)
            except ValidationError:
                continue
            digest = source.get("sha256")
            if not isinstance(digest, str) or sha256_file(source_file) != digest:
                continue
            for declaration in requested:
                matches[str(declaration["name"])].append(declaration)
        return matches

    matches = current_matches()
    if any(len(rows) != 1 for rows in matches.values()):
        # New or edited declarations are exceptional.  Refresh once, then use
        # the same exact source-digest test.  The common registration path is
        # therefore sub-second even in a multi-thousand-file Lean project.
        scan_lean_graph(paths)
        matches = current_matches()
    result: dict[str, dict[str, Any]] = {}
    for declaration_name, rows_for_name in matches.items():
        if len(rows_for_name) != 1:
            raise ValidationError(
                f"expected exactly one parsed Lean declaration {declaration_name}, "
                f"found {len(rows_for_name)}"
            )
        result[declaration_name] = rows_for_name[0]
    return result


def _cached_lean_declaration(paths: ProjectPaths, declaration_name: str) -> dict[str, Any]:
    return _cached_lean_declarations(paths, {declaration_name})[declaration_name]


def _fresh_lean_declaration_matches(
    paths: ProjectPaths, declaration_names: set[str]
) -> dict[str, list[dict[str, Any]]]:
    """Return all current exact-name matches after one official parser refresh."""

    scan_lean_graph(paths)
    config = _load_config(paths)
    cache = load_json_stable(config.parse_cache_path)
    if (
        not isinstance(cache, dict)
        or cache.get("schema_version") != LEAN_PARSE_CACHE_SCHEMA_VERSION
        or not isinstance(cache.get("sources"), dict)
    ):
        raise ValidationError("fresh Lean declaration parser cache is unavailable")
    matches: dict[str, list[dict[str, Any]]] = {
        name: [] for name in declaration_names
    }
    for source_path, source in cache["sources"].items():
        if not isinstance(source_path, str) or not isinstance(source, dict):
            continue
        digest = source.get("sha256")
        declarations = source.get("declarations")
        if not isinstance(digest, str) or not isinstance(declarations, list):
            continue
        try:
            source_file = resolve_inside(paths.root, source_path, must_exist=True)
        except ValidationError:
            continue
        if sha256_file(source_file) != digest:
            continue
        for declaration in declarations:
            if not isinstance(declaration, dict):
                continue
            name = declaration.get("name")
            if name not in matches:
                continue
            matches[str(name)].append(
                {
                    **declaration,
                    "_source_path": source_path.replace("\\", "/"),
                    "_source_sha256": digest,
                }
            )
    return matches


def _merge_component_roles(
    existing: dict[str, Any],
    expected: dict[str, Any],
    requested_roles: list[str],
    *,
    allow_canonical_gate_output_rebind: bool = False,
    allow_correction_gate_output_definition_rebind: bool = False,
    allow_correction_gate_output_kind_rebind: bool = False,
    allow_correction_gate_output_role_rebind: bool = False,
) -> bool:
    """Merge roles only when the semantic identity is byte-for-byte stable.

    One mathematical definition may legitimately serve several semantic roles.
    Repeating `component add` is therefore an idempotent enrichment operation,
    but it must never become a way to mutate the declaration, pinned hash, or
    prose definition hidden behind an existing component id.
    """

    drifted = [
        key
        for key, value in expected.items()
        if key != "roles" and existing.get(key) != value
    ]
    evidence_kind = existing.get("evidence_kind")
    completable_identity_fields = {
        "lean-definition": {"declaration", "declaration_sha256"},
        "reference-definition": {"reference_id"},
        "gate-output-definition": {
            "producer_entity_id",
            "planned_declaration",
            "reference_id",
        },
        "gate-output-theorem": {
            "producer_entity_id",
            "planned_declaration",
            "reference_id",
        },
    }.get(str(evidence_kind), set())
    completed_fields = [
        key
        for key in drifted
        if key in completable_identity_fields
        and existing.get(key) in {None, ""}
        and expected.get(key) not in {None, ""}
    ]
    for key in completed_fields:
        existing[key] = expected[key]
    drifted = [key for key in drifted if key not in completed_fields]
    canonical_rebind = bool(
        allow_canonical_gate_output_rebind
        and existing.get("evidence_kind") in GATE_OUTPUT_EVIDENCE_KINDS
        and existing.get("evidence_kind") == expected.get("evidence_kind")
        and existing.get("producer_entity_id") == expected.get("producer_entity_id")
        and drifted == ["planned_declaration"]
    )
    correction_definition_rebind = bool(
        allow_correction_gate_output_definition_rebind
        and existing.get("evidence_kind") in GATE_OUTPUT_EVIDENCE_KINDS
        and existing.get("evidence_kind") == expected.get("evidence_kind")
        and existing.get("producer_entity_id") == expected.get("producer_entity_id")
        and drifted == ["definition"]
    )
    correction_kind_rebind = bool(
        allow_correction_gate_output_kind_rebind
        and existing.get("evidence_kind") == "gate-output-definition"
        and expected.get("evidence_kind") == "gate-output-theorem"
        and existing.get("producer_entity_id") == expected.get("producer_entity_id")
        and existing.get("planned_declaration") == expected.get("planned_declaration")
        and existing.get("reference_id") == expected.get("reference_id")
        and existing.get("definition") == expected.get("definition")
        and drifted == ["evidence_kind"]
    )
    correction_role_rebind = bool(
        allow_correction_gate_output_role_rebind
        and existing.get("evidence_kind") == "gate-output-theorem"
        and expected.get("evidence_kind") == "gate-output-theorem"
        and existing.get("producer_entity_id") == expected.get("producer_entity_id")
        and existing.get("planned_declaration") == expected.get("planned_declaration")
        and existing.get("reference_id") == expected.get("reference_id")
        and existing.get("definition") == expected.get("definition")
        and not drifted
    )
    if (
        drifted
        and not canonical_rebind
        and not correction_definition_rebind
        and not correction_kind_rebind
        and not correction_role_rebind
    ):
        raise ValidationError(
            f"semantic component {expected['id']} identity drifted in: "
            + ", ".join(sorted(drifted))
        )
    current_roles = existing.get("roles")
    if (
        not isinstance(current_roles, list)
        or current_roles != sorted(set(current_roles))
        or not all(role in SEMANTIC_COMPONENT_ROLES for role in current_roles)
    ):
        raise ValidationError(
            f"semantic component {expected['id']} has malformed existing roles"
        )
    merged = (
        sorted(set(requested_roles))
        if correction_kind_rebind or correction_role_rebind
        else sorted(set(current_roles) | set(requested_roles))
    )
    if canonical_rebind:
        # The caller has already derived this value from the same live
        # producer entity's exact close contract and verified that the
        # component is one of its recipe outputs.  This is the only safe
        # planned-declaration rebind; arbitrary identity mutation remains
        # fail-closed above.
        existing["planned_declaration"] = expected["planned_declaration"]
    if correction_definition_rebind:
        # A reviewed correction may discover that the prose semantic identity
        # of an output was stale even though its exact producer and planned
        # close declaration are unchanged.  The batch caller permits this only
        # for the same producer while that producer has a live correction
        # claim; arbitrary component identity edits remain fail-closed.
        existing["definition"] = expected["definition"]
    if correction_kind_rebind:
        # A close theorem is an executable result, not a reusable definition.
        # Under the producer's active correction claim, permit this one-way
        # classification repair and replace (rather than union) result roles.
        existing["evidence_kind"] = "gate-output-theorem"
    if (
        merged == current_roles
        and not canonical_rebind
        and not correction_definition_rebind
        and not correction_kind_rebind
        and not correction_role_rebind
        and not completed_fields
    ):
        return False
    existing["roles"] = merged
    return True


def _run_component_gate_output_rebind_self_check() -> None:
    """Only an explicit caller may rebind one same-producer output declaration."""

    existing = {
        "id": "SEM-SELF-CHECK-OUTPUT",
        "evidence_kind": "gate-output-definition",
        "producer_entity_id": "ENT-SELF-CHECK",
        "planned_declaration": "Gate.close",
        "reference_id": "REF-SELF-CHECK",
        "definition": "The exact self-check semantic output definition.",
        "roles": ["object"],
    }
    expected = {**existing, "planned_declaration": "Gate.semanticDefinition"}
    try:
        _merge_component_roles(dict(existing), expected, ["object"])
    except ValidationError:
        pass
    else:
        raise ValidationError(
            "gate-output declaration rebind bypassed explicit correction authorization"
        )
    rebound = dict(existing)
    if not _merge_component_roles(
        rebound,
        expected,
        ["object"],
        allow_canonical_gate_output_rebind=True,
    ) or rebound.get("planned_declaration") != "Gate.semanticDefinition":
        raise ValidationError("authorized gate-output declaration rebind did not apply")
    invalid_rows = [
        {**expected, "producer_entity_id": "ENT-OTHER"},
        {**expected, "definition": "A drifted semantic definition."},
    ]
    for invalid in invalid_rows:
        try:
            _merge_component_roles(
                dict(existing),
                invalid,
                ["object"],
                allow_canonical_gate_output_rebind=True,
            )
        except ValidationError:
            continue
        raise ValidationError(
            "gate-output declaration rebind accepted cross-producer or extra identity drift"
        )


def _materialize_planned_component(
    existing: dict[str, Any],
    expected: dict[str, Any],
    requested_roles: list[str],
) -> bool:
    if existing.get("evidence_kind") not in {
        "reference-definition",
        "gate-output-definition",
        "gate-output-theorem",
    }:
        return _merge_component_roles(existing, expected, requested_roles)
    if existing.get("definition") != expected.get("definition"):
        raise ValidationError(
            f"semantic component {expected['id']} planned definition drifted during "
            "Lean materialization"
        )
    current_roles = existing.get("roles")
    if (
        not isinstance(current_roles, list)
        or current_roles != sorted(set(current_roles))
        or not all(role in SEMANTIC_COMPONENT_ROLES for role in current_roles)
    ):
        raise ValidationError(
            f"semantic component {expected['id']} has malformed existing roles"
        )
    materialized = dict(expected)
    materialized["roles"] = sorted(set(current_roles) | set(requested_roles))
    if existing.get("evidence_kind") in GATE_OUTPUT_EVIDENCE_KINDS:
        for key in ("producer_entity_id", "planned_declaration", "reference_id"):
            if key in existing:
                materialized[key] = existing[key]
    existing.clear()
    existing.update(materialized)
    return True


def _semantic_component_exact_alias(
    existing: dict[str, Any], expected: dict[str, Any]
) -> bool:
    """Return true only for two ids naming one exact producer-backed object.

    A parser-backed definition may supersede the planning-time gate-output row
    for the same declaration.  Those rows are evidence variants of one
    semantic entity, not two reusable entities.  Keep the comparison narrow:
    definition text, roles, paper reference, producer, and declaration FQN all
    have to agree exactly.
    """

    existing_id = str(existing.get("id", "")).strip()
    expected_id = str(expected.get("id", "")).strip()
    if not existing_id or not expected_id or existing_id == expected_id:
        return False
    existing_declaration = str(
        existing.get("declaration") or existing.get("planned_declaration") or ""
    ).strip()
    expected_declaration = str(
        expected.get("declaration") or expected.get("planned_declaration") or ""
    ).strip()
    producer = str(existing.get("producer_entity_id", "")).strip()
    if not producer or producer != str(expected.get("producer_entity_id", "")).strip():
        return False
    return (
        existing_declaration != ""
        and existing_declaration == expected_declaration
        and existing.get("definition") == expected.get("definition")
        and sorted(existing.get("roles", [])) == sorted(expected.get("roles", []))
        and existing.get("reference_id") == expected.get("reference_id")
    )


def _cmd_lean_component_add(args: argparse.Namespace) -> int:
    paths = _project(args)
    config = _load_config(paths)
    declaration = _cached_lean_declaration(paths, args.declaration)
    kind = str(declaration.get("kind", ""))
    if kind not in SEMANTIC_COMPONENT_DECLARATION_KINDS:
        raise ValidationError(
            "a semantic component must bind an existing mathematical definition; "
            f"{args.declaration} is {kind or 'unknown'}"
        )
    roles = sorted(set(args.role))
    unknown_roles = sorted(set(roles) - SEMANTIC_COMPONENT_ROLES)
    if unknown_roles:
        raise ValidationError("unknown semantic component roles: " + ", ".join(unknown_roles))
    if not roles:
        raise ValidationError("a semantic component requires at least one role")
    text = str(declaration.get("text", ""))
    expected = {
        "id": args.component_id,
        "evidence_kind": "lean-definition",
        "declaration": args.declaration,
        "declaration_sha256": sha256_bytes(text.encode("utf-8")),
        "definition": args.definition,
        "roles": roles,
    }
    with registry_lock(paths.lock):
        registry = load_json(config.semantic_components_path)
        components = registry.get("components") if isinstance(registry, dict) else None
        if not isinstance(components, list):
            raise ValidationError("Lean semantic component registry is malformed")
        existing = next(
            (
                row
                for row in components
                if isinstance(row, dict) and row.get("id") == args.component_id
            ),
            None,
        )
        changed = False
        if existing is not None:
            if args.materialize_planned:
                changed = _materialize_planned_component(existing, expected, roles)
            else:
                changed = _merge_component_roles(existing, expected, roles)
        else:
            owner = next(
                (
                    row.get("id")
                    for row in components
                    if isinstance(row, dict) and row.get("declaration") == args.declaration
                ),
                None,
            )
            if owner is not None:
                raise ValidationError(
                    f"Lean declaration {args.declaration} is already semantic component "
                    f"{owner}; reuse that exact id"
                )
            components.append(expected)
            changed = True
        if changed:
            components.sort(key=lambda row: str(row.get("id", "")))
            atomic_write_batch({config.semantic_components_path: canonical_bytes(registry)})
    synchronized, blocked = _sync_component_consumer_scopes(
        paths, config, {args.component_id}
    )
    verb = "updated" if changed and existing is not None else "registered" if changed else "kept"
    print(
        f"{verb} Lean semantic component {args.component_id} -> {args.declaration}; "
        f"roles={','.join(sorted(set(existing['roles'] if existing is not None else roles)))}"
        f"; scoped_plan_synced={synchronized}; scoped_plan_blocked={blocked}"
    )
    return 0


def _cmd_lean_component_add_reference(args: argparse.Namespace) -> int:
    paths = _project(args)
    config = _load_config(paths)
    references = load_json(paths.references)
    reference_rows = references.get("references", []) if isinstance(references, dict) else []
    if not any(
        isinstance(row, dict) and row.get("id") == args.reference
        for row in reference_rows
    ):
        raise ValidationError(f"unknown pinned reference: {args.reference}")
    roles = sorted(set(args.role))
    expected = {
        "id": args.component_id,
        "evidence_kind": "reference-definition",
        "reference_id": args.reference,
        "definition": args.definition,
        "roles": roles,
    }
    with registry_lock(paths.lock):
        registry = load_json(config.semantic_components_path)
        components = registry.get("components") if isinstance(registry, dict) else None
        if not isinstance(components, list):
            raise ValidationError("Lean semantic component registry is malformed")
        existing = next(
            (
                row
                for row in components
                if isinstance(row, dict) and row.get("id") == args.component_id
            ),
            None,
        )
        changed = False
        if existing is not None:
            changed = _merge_component_roles(existing, expected, roles)
        else:
            owner = next(
                (
                    row.get("id")
                    for row in components
                    if isinstance(row, dict)
                    and row.get("evidence_kind") == "reference-definition"
                    and row.get("reference_id") == args.reference
                    and row.get("definition") == args.definition
                ),
                None,
            )
            if owner is not None:
                raise ValidationError(
                    "the same pinned reference definition is already semantic component "
                    f"{owner}; reuse that exact id"
                )
            components.append(expected)
            changed = True
        if changed:
            components.sort(key=lambda row: str(row.get("id", "")))
            atomic_write_batch({config.semantic_components_path: canonical_bytes(registry)})
    synchronized, blocked = _sync_component_consumer_scopes(
        paths, config, {args.component_id}
    )
    print(
        f"{'updated' if changed and existing is not None else 'registered' if changed else 'kept'} "
        f"reference semantic component {args.component_id} -> {args.reference}; "
        f"roles={','.join(sorted(set(existing['roles'] if existing is not None else roles)))}; "
        "it is planning-only until replaced by a Lean definition; "
        f"scoped_plan_synced={synchronized}; scoped_plan_blocked={blocked}"
    )
    return 0


def _canonical_gate_output_registration(
    paths: ProjectPaths,
    config: Any,
    *,
    component_id: str,
    producer_entity_id: str,
    planned_declaration: str,
    requested_roles: list[str],
    bind_to_close: bool = False,
) -> tuple[str, list[str], Path, bytes]:
    """Derive one gate output's declaration and semantic roles from its producer.

    A gate output is not an independent hand-maintained registry fact.  The
    producer manifest fixes whether the component is exposed by its recipe and
    which semantic-profile roles it occupies.  The exact planned declaration
    remains an explicit identity field supplied by the reviewed payload: one
    recipe step may introduce several helper definitions and a close theorem,
    so the engine must not guess that they are all the step's ``produces``
    declaration.  A separate explicit rebind transaction handles the rare
    stale-output-to-close migration.
    """

    unit_dir = _entity_unit_dir_from_manifest(paths, config, producer_entity_id)
    manifest_path = unit_dir / config.gate_manifest_name
    manifest_bytes = manifest_path.read_bytes()
    manifest = json.loads(manifest_bytes.decode("utf-8"))
    if not isinstance(manifest, dict):
        raise ValidationError(
            f"gate-output producer manifest is malformed: {producer_entity_id}"
        )
    lean_contract = manifest.get("lean_contract")
    if not isinstance(lean_contract, dict):
        raise ValidationError(
            f"gate-output producer lacks lean_contract: {producer_entity_id}"
        )
    close_declaration = str(lean_contract.get("close_declaration", "")).strip()
    if not close_declaration:
        raise ValidationError(
            f"gate-output producer lacks close_declaration: {producer_entity_id}"
        )
    proof_contract = manifest.get("proof_contract")
    recipe = (
        proof_contract.get("recipe", [])
        if isinstance(proof_contract, dict)
        else []
    )
    declared_output = False
    for step in recipe if isinstance(recipe, list) else []:
        if not isinstance(step, dict):
            continue
        outputs = step.get("output_component_ids", [])
        if isinstance(outputs, list) and component_id in outputs:
            declared_output = True
            break
    if not declared_output:
        raise ValidationError(
            f"gate-output component {component_id} is not declared by the proof recipe "
            f"of {producer_entity_id}"
        )
    profile = (
        manifest.get("mathematical_definition", {})
        .get("semantic_profile", {})
        .get("component_ids", {})
    )
    if not isinstance(profile, dict):
        raise ValidationError(
            f"gate-output producer lacks semantic component profile: {producer_entity_id}"
        )
    inferred_roles: set[str] = set()
    for role in ("object", "scope", "normalization"):
        value = profile.get(role)
        values = [value] if isinstance(value, str) else value if isinstance(value, list) else []
        if component_id in values:
            inferred_roles.add(role)
    if not inferred_roles:
        raise ValidationError(
            f"gate-output component {component_id} is not used by the semantic profile "
            f"of {producer_entity_id}"
        )
    return (
        close_declaration if bind_to_close else planned_declaration,
        sorted(set(requested_roles) | inferred_roles),
        manifest_path,
        manifest_bytes,
    )


def _cmd_lean_component_add_batch(args: argparse.Namespace) -> int:
    paths = _project(args)
    config = _load_config(paths)
    spec_path = resolve_inside(paths.root, args.file, must_exist=True)
    spec = load_json(spec_path)
    rows = spec.get("components") if isinstance(spec, dict) and spec.get("schema_version") == 1 else None
    if not isinstance(rows, list) or not rows:
        raise ValidationError("component batch must be schema_version 1 with a nonempty components array")
    requested_ids = list(dict.fromkeys(args.component or []))
    if requested_ids:
        rows_by_id: dict[str, list[dict[str, Any]]] = {}
        for row in rows:
            if isinstance(row, dict):
                rows_by_id.setdefault(str(row.get("id", "")).strip(), []).append(row)
        missing = sorted(component_id for component_id in requested_ids if component_id not in rows_by_id)
        repeated = sorted(
            component_id
            for component_id in requested_ids
            if len(rows_by_id.get(component_id, [])) != 1
        )
        if missing:
            raise ValidationError(
                "requested semantic components are absent from batch: " + ", ".join(missing)
            )
        if repeated:
            raise ValidationError(
                "requested semantic components are not unique in batch: " + ", ".join(repeated)
            )
        rows = [rows_by_id[component_id][0] for component_id in requested_ids]
    lean_names = {
        str(row.get("declaration"))
        for row in rows
        if isinstance(row, dict) and row.get("evidence_kind") == "lean-definition"
    }
    declarations = _cached_lean_declarations(paths, lean_names) if lean_names else {}
    references = load_json(paths.references)
    known_references = {
        row.get("id")
        for row in references.get("references", [])
        if isinstance(row, dict)
    } if isinstance(references, dict) else set()
    additions: list[dict[str, Any]] = []
    batch_ids: set[str] = set()
    batch_declarations: set[str] = set()
    producer_manifest_snapshots: dict[Path, bytes] = {}
    validated_output_count = 0
    for number, row in enumerate(rows):
        if not isinstance(row, dict):
            raise ValidationError(f"component batch row {number} must be an object")
        component_id = str(row.get("id", "")).strip()
        if not re.fullmatch(r"SEM-[A-Z0-9][A-Z0-9-]*", component_id):
            raise ValidationError(f"invalid component id in batch row {number}: {component_id}")
        if component_id in batch_ids:
            raise ValidationError(f"semantic component repeats in batch: {component_id}")
        definition = str(row.get("definition", "")).strip()
        if len(definition) < 24:
            raise ValidationError(f"semantic component {component_id} needs a concrete definition")
        roles = row.get("roles")
        if (
            not isinstance(roles, list)
            or not roles
            or not all(isinstance(role, str) and role in SEMANTIC_COMPONENT_ROLES for role in roles)
            or len(roles) != len(set(roles))
        ):
            raise ValidationError(f"semantic component {component_id} has invalid roles")
        roles = sorted(roles)
        evidence_kind = row.get("evidence_kind")
        if evidence_kind == "lean-definition":
            declaration_name = str(row.get("declaration", "")).strip()
            if declaration_name in batch_declarations:
                raise ValidationError(f"Lean declaration repeats in component batch: {declaration_name}")
            declaration = declarations[declaration_name]
            kind = str(declaration.get("kind", ""))
            if kind not in SEMANTIC_COMPONENT_DECLARATION_KINDS:
                raise ValidationError(
                    f"semantic component {component_id} must bind a definition, not {kind or 'unknown'}"
                )
            additions.append(
                {
                    "id": component_id,
                    "evidence_kind": "lean-definition",
                    "declaration": declaration_name,
                    "declaration_sha256": sha256_bytes(
                        str(declaration.get("text", "")).encode("utf-8")
                    ),
                    "definition": definition,
                    "roles": roles,
                }
            )
            batch_declarations.add(declaration_name)
        elif evidence_kind == "reference-definition":
            reference_id = str(row.get("reference_id", "")).strip()
            if reference_id not in known_references:
                raise ValidationError(f"unknown pinned reference: {reference_id}")
            additions.append(
                {
                    "id": component_id,
                    "evidence_kind": "reference-definition",
                    "reference_id": reference_id,
                    "definition": definition,
                    "roles": roles,
                }
            )
        elif evidence_kind in GATE_OUTPUT_EVIDENCE_KINDS:
            reference_id = str(row.get("reference_id", "")).strip()
            producer_entity_id = str(row.get("producer_entity_id", "")).strip()
            planned_declaration = str(row.get("planned_declaration", "")).strip()
            if reference_id not in known_references:
                raise ValidationError(f"unknown pinned reference: {reference_id}")
            if not producer_entity_id or not planned_declaration:
                raise ValidationError(
                    f"semantic component {component_id} needs producer_entity_id "
                    "and planned_declaration"
                )
            (
                canonical_declaration,
                roles,
                producer_manifest_path,
                producer_manifest_bytes,
            ) = _canonical_gate_output_registration(
                paths,
                config,
                component_id=component_id,
                producer_entity_id=producer_entity_id,
                planned_declaration=planned_declaration,
                requested_roles=roles,
            )
            previous_snapshot = producer_manifest_snapshots.get(producer_manifest_path)
            if previous_snapshot is not None and previous_snapshot != producer_manifest_bytes:
                raise ValidationError(
                    f"gate-output producer changed while reading component batch: "
                    f"{producer_entity_id}"
                )
            producer_manifest_snapshots[producer_manifest_path] = producer_manifest_bytes
            if roles != sorted(row["roles"]):
                validated_output_count += 1
            planned_declaration = canonical_declaration
            additions.append(
                {
                    "id": component_id,
                    "evidence_kind": evidence_kind,
                    "producer_entity_id": producer_entity_id,
                    "planned_declaration": planned_declaration,
                    "reference_id": reference_id,
                    "definition": definition,
                    "roles": roles,
                }
            )
        else:
            raise ValidationError(f"semantic component {component_id} has invalid evidence_kind")
        batch_ids.add(component_id)
    changed_count = 0
    merged_count = 0
    added_count = 0
    with registry_lock(paths.lock):
        for manifest_path, snapshot in producer_manifest_snapshots.items():
            if manifest_path.read_bytes() != snapshot:
                raise ValidationError(
                    "gate-output producer changed concurrently during component registration: "
                    + project_relative(paths.root, manifest_path)
                )
        registry = load_json(config.semantic_components_path)
        components = registry.get("components") if isinstance(registry, dict) else None
        if not isinstance(components, list):
            raise ValidationError("Lean semantic component registry is malformed")
        components_by_id: dict[str, dict[str, Any]] = {}
        declaration_owners: dict[str, str] = {}
        reference_definition_owners: dict[tuple[str, str], str] = {}
        for component in components:
            if not isinstance(component, dict):
                continue
            existing_id = component.get("id")
            if not isinstance(existing_id, str) or not existing_id:
                continue
            if existing_id in components_by_id:
                raise ValidationError(
                    f"semantic component registry repeats id: {existing_id}"
                )
            components_by_id[existing_id] = component
            declaration = component.get("declaration")
            if isinstance(declaration, str) and declaration:
                declaration_owners.setdefault(declaration, existing_id)
            if component.get("evidence_kind") == "reference-definition":
                reference_id = component.get("reference_id")
                component_definition = component.get("definition")
                if isinstance(reference_id, str) and isinstance(
                    component_definition, str
                ):
                    reference_definition_owners.setdefault(
                        (reference_id, component_definition), existing_id
                    )
        correction_owned_entity_ids = {
            str(row.get("entity_id", "")).strip()
            for row in active_lean_entity_claims(paths)
            if row.get("mode") == "correction"
        }
        for expected in additions:
            existing = components_by_id.get(expected["id"])
            if existing is not None:
                if (
                    existing.get("evidence_kind") == "reference-definition"
                    and expected.get("evidence_kind") in GATE_OUTPUT_EVIDENCE_KINDS
                ):
                    # Planning begins with an exact paper-backed semantic object,
                    # then the first faithful Lean producer makes that same object
                    # executable.  The gate-output row above has already been
                    # checked against the producer's recipe, semantic profile, and
                    # close contract, so this is a monotone evidence upgrade rather
                    # than an identity mutation.
                    if (
                        existing.get("definition") != expected.get("definition")
                        or existing.get("reference_id") != expected.get("reference_id")
                    ):
                        raise ValidationError(
                            f"semantic component {expected['id']} reference-to-output "
                            "upgrade drifted in definition or reference_id"
                        )
                    current_roles = existing.get("roles")
                    if (
                        not isinstance(current_roles, list)
                        or current_roles != sorted(set(current_roles))
                        or not all(
                            role in SEMANTIC_COMPONENT_ROLES for role in current_roles
                        )
                    ):
                        raise ValidationError(
                            f"semantic component {expected['id']} has malformed existing roles"
                        )
                    upgraded = dict(expected)
                    upgraded["roles"] = sorted(
                        set(current_roles) | set(expected["roles"])
                    )
                    reference_definition_owners.pop(
                        (
                            str(existing.get("reference_id", "")),
                            str(existing.get("definition", "")),
                        ),
                        None,
                    )
                    existing.clear()
                    existing.update(upgraded)
                    changed_count += 1
                    merged_count += 1
                    continue
                if _merge_component_roles(
                    existing,
                    expected,
                    expected["roles"],
                    allow_canonical_gate_output_rebind=(
                        expected.get("evidence_kind") in GATE_OUTPUT_EVIDENCE_KINDS
                        and str(expected.get("producer_entity_id", "")).strip()
                        in correction_owned_entity_ids
                    ),
                    allow_correction_gate_output_definition_rebind=(
                        expected.get("evidence_kind") in GATE_OUTPUT_EVIDENCE_KINDS
                        and str(expected.get("producer_entity_id", "")).strip()
                        in correction_owned_entity_ids
                    ),
                    allow_correction_gate_output_kind_rebind=(
                        expected.get("evidence_kind") == "gate-output-theorem"
                        and str(expected.get("producer_entity_id", "")).strip()
                        in correction_owned_entity_ids
                    ),
                    allow_correction_gate_output_role_rebind=(
                        expected.get("evidence_kind") == "gate-output-theorem"
                        and str(expected.get("producer_entity_id", "")).strip()
                        in correction_owned_entity_ids
                    ),
                ):
                    changed_count += 1
                    merged_count += 1
                continue
            aliases = sorted(
                str(component.get("id"))
                for component in components
                if isinstance(component, dict)
                and _semantic_component_exact_alias(component, expected)
            )
            if aliases:
                raise ValidationError(
                    f"semantic component {expected['id']} exactly aliases existing "
                    f"component {aliases[0]}; reuse that exact id"
                )
            if expected["evidence_kind"] == "lean-definition":
                owner = declaration_owners.get(expected["declaration"])
                if owner is not None:
                    raise ValidationError(
                        f"Lean declaration {expected['declaration']} is already semantic "
                        f"component {owner}; reuse that exact id"
                    )
            elif expected["evidence_kind"] == "reference-definition":
                owner = reference_definition_owners.get(
                    (expected["reference_id"], expected["definition"])
                )
                if owner is not None:
                    raise ValidationError(
                        "the same pinned reference definition is already semantic component "
                        f"{owner}; reuse that exact id"
                    )
            components.append(expected)
            components_by_id[expected["id"]] = expected
            if expected["evidence_kind"] == "lean-definition":
                declaration_owners[expected["declaration"]] = expected["id"]
            elif expected["evidence_kind"] == "reference-definition":
                reference_definition_owners[
                    (expected["reference_id"], expected["definition"])
                ] = expected["id"]
            changed_count += 1
            added_count += 1
        if changed_count:
            components.sort(key=lambda row: str(row.get("id", "")))
            atomic_write_batch({config.semantic_components_path: canonical_bytes(registry)})
    synchronized, blocked = _sync_component_consumer_scopes(
        paths, config, {row["id"] for row in additions}
    )
    print(
        f"processed {len(additions)} Lean semantic components "
        f"({added_count} added, {merged_count} role merges, "
        f"{len(additions) - added_count - merged_count} unchanged) from "
        f"{project_relative(paths.root, spec_path)}; "
        f"{validated_output_count} gate outputs gained inferred semantic roles; "
        f"scoped_plan_synced={synchronized}; scoped_plan_blocked={blocked}"
    )
    return 0


def _cmd_lean_component_rebind_output(args: argparse.Namespace) -> int:
    """Explicitly move one planned output to its producer's close theorem.

    ``add-batch`` deliberately cannot mutate semantic identity.  This command
    is the narrow reviewed migration for a stale output row: it derives the
    only permitted destination from the same producer's live close contract,
    verifies recipe exposure and semantic-profile use, then reconciles only
    exact consumers.
    """

    if not args.to_producer_close:
        raise ValidationError("rebind-output requires --to-producer-close")
    paths = _project(args)
    config = _load_config(paths)
    registry = load_json(config.semantic_components_path)
    components = registry.get("components") if isinstance(registry, dict) else None
    if not isinstance(components, list):
        raise ValidationError("Lean semantic component registry is malformed")
    existing = next(
        (
            row
            for row in components
            if isinstance(row, dict) and row.get("id") == args.component_id
        ),
        None,
    )
    if not isinstance(existing, dict):
        raise ValidationError(f"unknown semantic component: {args.component_id}")
    evidence_kind = existing.get("evidence_kind")
    if evidence_kind in GATE_OUTPUT_EVIDENCE_KINDS:
        producer_entity_id = str(existing.get("producer_entity_id", "")).strip()
        current_planned = str(existing.get("planned_declaration", "")).strip()
    elif evidence_kind == "lean-definition":
        # Recover the short-lived legacy state in which an
        # existing-producer theorem output was incorrectly recorded as a
        # reusable Lean definition.  The unique owning manifest and its exact
        # declaration hash are required; unrelated definitions remain sealed.
        legacy_declaration = str(existing.get("declaration", "")).strip()
        legacy_hash = str(existing.get("declaration_sha256", "")).strip().lower()
        candidates: list[tuple[str, Path, bytes, dict[str, Any]]] = []
        for manifest_path in sorted(
            config.gate_units_root.rglob(config.gate_manifest_name)
        ):
            try:
                manifest_bytes = manifest_path.read_bytes()
                manifest = json.loads(manifest_bytes.decode("utf-8"))
            except (OSError, UnicodeDecodeError, json.JSONDecodeError):
                continue
            if not isinstance(manifest, dict) or manifest.get("gate_kind") != "existing-producer":
                continue
            profile = (
                manifest.get("mathematical_definition", {})
                .get("semantic_profile", {})
                .get("component_ids", {})
            )
            if not isinstance(profile, dict):
                continue
            used = {
                component_id
                for role in ("object", "scope", "normalization")
                for component_id in (
                    [profile.get(role)]
                    if isinstance(profile.get(role), str)
                    else profile.get(role)
                    if isinstance(profile.get(role), list)
                    else []
                )
                if isinstance(component_id, str)
            }
            pinned = manifest.get("existing_producer")
            if (
                args.component_id in used
                and isinstance(pinned, dict)
                and pinned.get("declaration") == legacy_declaration
                and str(pinned.get("declaration_sha256", "")).lower() == legacy_hash
            ):
                entity_id = str(manifest.get("entity_id", "")).strip()
                if entity_id:
                    candidates.append((entity_id, manifest_path, manifest_bytes, manifest))
        if len(candidates) != 1:
            raise ValidationError(
                "rebind-output requires a gate output, or one uniquely "
                "identifiable legacy theorem output of an existing-producer"
            )
        producer_entity_id = candidates[0][0]
        current_planned = legacy_declaration
    else:
        raise ValidationError("rebind-output requires a gate output")
    roles = existing.get("roles")
    if not producer_entity_id or not current_planned or not isinstance(roles, list):
        raise ValidationError("gate-output component identity is malformed")

    # Existing-producer leaves have no local close theorem: their output is
    # materialized by the pinned premise-free declaration itself.  Bind that
    # declaration directly instead of encouraging a wrapper theorem.
    producer_unit_dir = _entity_unit_dir_from_manifest(
        paths, config, producer_entity_id
    )
    producer_manifest_path = producer_unit_dir / config.gate_manifest_name
    producer_manifest_bytes = producer_manifest_path.read_bytes()
    producer_manifest = json.loads(producer_manifest_bytes.decode("utf-8"))
    if (
        isinstance(producer_manifest, dict)
        and producer_manifest.get("gate_kind") == "existing-producer"
    ):
        lean_contract = producer_manifest.get("lean_contract")
        existing_producer = producer_manifest.get("existing_producer")
        if not isinstance(lean_contract, dict) or not isinstance(
            existing_producer, dict
        ):
            raise ValidationError(
                f"existing-producer manifest is incomplete: {producer_entity_id}"
            )
        declaration = str(
            lean_contract.get("existing_producer_declaration", "")
        ).strip()
        pinned_declaration = str(existing_producer.get("declaration", "")).strip()
        declaration_sha256 = str(
            existing_producer.get("declaration_sha256", "")
        ).strip()
        if not declaration or declaration != pinned_declaration:
            raise ValidationError(
                "existing-producer Lean contract does not match its pinned declaration"
            )
        if not re.fullmatch(r"[0-9a-fA-F]{64}", declaration_sha256):
            raise ValidationError(
                "existing-producer declaration hash must be a 64-digit SHA-256"
            )
        profile = (
            producer_manifest.get("mathematical_definition", {})
            .get("semantic_profile", {})
            .get("component_ids", {})
        )
        if not isinstance(profile, dict):
            raise ValidationError(
                f"existing-producer lacks semantic component profile: {producer_entity_id}"
            )
        inferred_roles: set[str] = set()
        for role in ("object", "scope", "normalization"):
            value = profile.get(role)
            values = (
                [value]
                if isinstance(value, str)
                else value
                if isinstance(value, list)
                else []
            )
            if args.component_id in values:
                inferred_roles.add(role)
        if not inferred_roles:
            raise ValidationError(
                f"gate-output component {args.component_id} is not used by the semantic "
                f"profile of {producer_entity_id}"
            )
        expected = {
            "id": args.component_id,
            "evidence_kind": "gate-output-definition",
            "producer_entity_id": producer_entity_id,
            "planned_declaration": declaration,
            "reference_id": producer_manifest.get("semantic_reference_id"),
            "definition": existing.get("definition"),
            "roles": sorted(set(roles) | inferred_roles),
        }
        with registry_lock(paths.lock):
            if producer_manifest_path.read_bytes() != producer_manifest_bytes:
                raise ValidationError(
                    "existing-producer changed concurrently during explicit rebind"
                )
            current_registry = load_json(config.semantic_components_path)
            current_components = (
                current_registry.get("components")
                if isinstance(current_registry, dict)
                else None
            )
            if not isinstance(current_components, list):
                raise ValidationError("Lean semantic component registry is malformed")
            current_index = next(
                (
                    index
                    for index, row in enumerate(current_components)
                    if isinstance(row, dict) and row.get("id") == args.component_id
                ),
                None,
            )
            if current_index is None or current_components[current_index] != existing:
                raise ValidationError(
                    "semantic component changed concurrently during explicit rebind"
                )
            current_components[current_index] = expected
            current_components.sort(key=lambda row: str(row.get("id", "")))
            atomic_write_batch(
                {config.semantic_components_path: canonical_bytes(current_registry)}
            )
        synchronized, blocked = _sync_component_consumer_scopes(
            paths, config, {args.component_id}
        )
        print(
            f"materialized existing-producer output {args.component_id} -> "
            f"{declaration}; roles={','.join(expected['roles'])}; "
            f"scoped_plan_synced={synchronized}; scoped_plan_blocked={blocked}"
        )
        return 0
    (
        close_declaration,
        inferred_roles,
        producer_manifest_path,
        producer_manifest_bytes,
    ) = _canonical_gate_output_registration(
        paths,
        config,
        component_id=args.component_id,
        producer_entity_id=producer_entity_id,
        planned_declaration=current_planned,
        requested_roles=roles,
        bind_to_close=True,
    )
    expected = {
        **existing,
        "planned_declaration": close_declaration,
        "roles": inferred_roles,
    }
    with registry_lock(paths.lock):
        if producer_manifest_path.read_bytes() != producer_manifest_bytes:
            raise ValidationError(
                "gate-output producer changed concurrently during explicit rebind"
            )
        current_registry = load_json(config.semantic_components_path)
        current_components = (
            current_registry.get("components")
            if isinstance(current_registry, dict)
            else None
        )
        if not isinstance(current_components, list):
            raise ValidationError("Lean semantic component registry is malformed")
        current = next(
            (
                row
                for row in current_components
                if isinstance(row, dict) and row.get("id") == args.component_id
            ),
            None,
        )
        if not isinstance(current, dict) or current != existing:
            raise ValidationError(
                "semantic component changed concurrently during explicit rebind"
            )
        changed = _merge_component_roles(
            current,
            expected,
            inferred_roles,
            allow_canonical_gate_output_rebind=True,
        )
        if changed:
            atomic_write_batch(
                {config.semantic_components_path: canonical_bytes(current_registry)}
            )
    synchronized, blocked = _sync_component_consumer_scopes(
        paths, config, {args.component_id}
    )
    print(
        f"{'rebound' if changed else 'kept'} gate output {args.component_id} -> "
        f"{close_declaration}; producer={producer_entity_id}; "
        f"scoped_plan_synced={synchronized}; scoped_plan_blocked={blocked}"
    )
    return 0


def _cmd_lean_refresh_basis(args: argparse.Namespace) -> int:
    """Refresh every parser-bound assembly-basis hash for one gate.

    This is deliberately entity-scoped.  It acknowledges source-level parser
    drift without validating or refreezing unrelated manifests that another
    worker may still be editing.
    """

    paths = _project(args)
    config = _load_config(paths)
    unit_dir = _entity_unit_dir_from_manifest(paths, config, args.entity)
    manifest_path = unit_dir / config.gate_manifest_name
    original = manifest_path.read_bytes()
    manifest = load_json(manifest_path)
    if not isinstance(manifest, dict):
        raise ValidationError("Lean gate manifest must be a JSON object")
    basis = manifest.get("assembly_basis")
    if not isinstance(basis, list) or not basis:
        raise ValidationError(f"Lean gate entity {args.entity} has no assembly_basis")
    names = {
        str(row.get("declaration", "")).strip()
        for row in basis
        if isinstance(row, dict) and str(row.get("declaration", "")).strip()
    }
    if not names:
        raise ValidationError(f"Lean gate entity {args.entity} has no parser-bound basis declaration")
    declarations = _cached_lean_declarations(paths, names)
    changed: list[str] = []
    refreshed_hashes: dict[str, str] = {}
    for number, row in enumerate(basis):
        if not isinstance(row, dict):
            raise ValidationError(f"assembly_basis {number} must be an object")
        declaration_name = str(row.get("declaration", "")).strip()
        if not declaration_name:
            continue
        refreshed = sha256_bytes(
            str(declarations[declaration_name].get("text", "")).encode("utf-8")
        )
        refreshed_hashes[declaration_name] = refreshed
        if row.get("declaration_sha256") != refreshed:
            row["declaration_sha256"] = refreshed
            changed.append(declaration_name)
    previous_attestation = manifest.get("adversarial_atomicity_attestation")
    if changed:
        manifest.pop("adversarial_atomicity_attestation", None)
    if args.resign_existing_review and changed:
        if not isinstance(previous_attestation, dict):
            raise ValidationError(
                f"Lean gate entity {args.entity} has no existing adversarial review to re-sign"
            )
        review = previous_attestation.get("review")
        if not isinstance(review, dict):
            raise ValidationError(
                f"Lean gate entity {args.entity} has malformed adversarial review evidence"
            )
        manifest["adversarial_atomicity_attestation"] = build_atomicity_attestation(
            manifest,
            reviewer=str(previous_attestation.get("reviewer", "")).strip(),
            reviewed_at_utc=utc_now(),
            fresh_agent_simulation=str(review.get("fresh_agent_simulation", "")).strip(),
            failure_probe=str(review.get("failure_probe", "")).strip(),
            black_box_audit=str(review.get("black_box_audit", "")).strip(),
        )
    original_registry = config.semantic_components_path.read_bytes()
    registry = load_json(config.semantic_components_path)
    components = registry.get("components") if isinstance(registry, dict) else None
    if not isinstance(components, list):
        raise ValidationError("Lean semantic component registry is malformed")
    basis_component_ids = {
        component_id
        for row in basis
        if isinstance(row, dict)
        for component_id in row.get("component_ids", [])
        if isinstance(component_id, str)
    }
    component_refresh_count = 0
    for component in components:
        if (
            not isinstance(component, dict)
            or component.get("id") not in basis_component_ids
            or component.get("evidence_kind") != "lean-definition"
        ):
            continue
        declaration_name = str(component.get("declaration", "")).strip()
        refreshed = refreshed_hashes.get(declaration_name)
        if refreshed is not None and component.get("declaration_sha256") != refreshed:
            component["declaration_sha256"] = refreshed
            component_refresh_count += 1
    if not changed and component_refresh_count == 0:
        print(f"kept current assembly-basis and matching component hashes for {args.entity}")
        return 0
    rollback_registry: bytes | None = None
    published_registry: bytes | None = None
    with registry_lock(paths.lock):
        if manifest_path.read_bytes() != original:
            raise ValidationError(
                f"Lean gate manifest changed concurrently while refreshing {args.entity}; retry"
            )
        writes = {manifest_path: canonical_bytes(manifest)}
        if component_refresh_count:
            # Refresh only the basis components selected above.  Unrelated
            # workers may legitimately add or correct other registry rows
            # while the Lean parser runs; a whole-file byte CAS made this
            # entity-scoped command livelock on active projects.  Preserve the
            # winning live registry and fail only if one of our selected rows
            # changed concurrently.
            rollback_registry = config.semantic_components_path.read_bytes()
            live_registry = json.loads(rollback_registry.decode("utf-8"))
            live_components = (
                live_registry.get("components")
                if isinstance(live_registry, dict)
                else None
            )
            if not isinstance(live_components, list):
                raise ValidationError("Lean semantic component registry is malformed")
            original_payload = json.loads(original_registry.decode("utf-8"))
            original_components = (
                original_payload.get("components")
                if isinstance(original_payload, dict)
                else None
            )
            if not isinstance(original_components, list):
                raise ValidationError("Lean semantic component registry is malformed")
            original_rows = {
                str(row.get("id", "")): row
                for row in original_components
                if isinstance(row, dict) and row.get("id") in basis_component_ids
            }
            expected_rows = {
                str(row.get("id", "")): row
                for row in components
                if isinstance(row, dict) and row.get("id") in basis_component_ids
            }
            live_rows = {
                str(row.get("id", "")): row
                for row in live_components
                if isinstance(row, dict) and row.get("id") in basis_component_ids
            }
            for component_id, expected_row in expected_rows.items():
                live_row = live_rows.get(component_id)
                original_row = original_rows.get(component_id)
                if live_row is None or original_row is None:
                    raise ValidationError(
                        f"basis semantic component disappeared concurrently: {component_id}"
                    )
                if canonical_bytes(live_row) != canonical_bytes(original_row):
                    raise ValidationError(
                        f"basis semantic component changed concurrently: {component_id}; retry"
                    )
                live_row["declaration_sha256"] = expected_row["declaration_sha256"]
            published_registry = canonical_bytes(live_registry)
            writes[config.semantic_components_path] = published_registry
        atomic_write_batch(writes)
    if args.resign_existing_review:
        expected_manifest = canonical_bytes(manifest)
        _validate_attestation_in_current_scope(
            paths,
            config,
            entity_id=args.entity,
            manifest_path=manifest_path,
            original_manifest=original,
            expected_manifest=expected_manifest,
            registry_path=(
                config.semantic_components_path if published_registry is not None else None
            ),
            original_registry=rollback_registry,
            expected_registry=published_registry,
        )
    print(
        f"refreshed {len(changed)} assembly-basis hashes and "
        f"{component_refresh_count} matching component hashes for {args.entity}"
        + (
            " and re-signed its existing adversarial review"
            if args.resign_existing_review and changed
            else ""
        )
        + "; refreeze the entity claim scope"
    )
    return 0


def _validate_attestation_in_current_scope(
    paths: ProjectPaths,
    config: Any,
    *,
    entity_id: str,
    manifest_path: Path,
    original_manifest: bytes,
    expected_manifest: bytes | None = None,
    registry_path: Path | None = None,
    original_registry: bytes | None = None,
    expected_registry: bytes | None = None,
) -> None:
    """Validate one newly signed manifest without scanning unrelated siblings.

    A compatibility lock is refreshed for exactly this entity before the
    focused scan.  If any step fails, both the manifest and claim lifecycle
    files are restored atomically.  Projects that have not frozen a plan yet
    retain the original full-scan attestation workflow.
    """

    lock_existed = config.plan_lock_path.is_file()
    claims_existed = config.entity_claims_path.is_file()
    original_lock = config.plan_lock_path.read_bytes() if lock_existed else None
    original_claims = config.entity_claims_path.read_bytes() if claims_existed else None
    upgraded_lock_bytes: bytes | None = None
    upgraded_frozen_at: str | None = None
    metadata_only_attestation_refresh = False
    if expected_manifest is not None:
        try:
            original_payload = json.loads(original_manifest.decode("utf-8"))
            expected_payload = json.loads(expected_manifest.decode("utf-8"))
            metadata_only_attestation_refresh = bool(
                isinstance(original_payload, dict)
                and isinstance(expected_payload, dict)
                and _manifest_contract_sha256(original_payload)
                == _manifest_contract_sha256(expected_payload)
                and validate_atomicity_attestation(expected_payload) is not None
            )
        except (UnicodeDecodeError, json.JSONDecodeError, ValidationError):
            metadata_only_attestation_refresh = False

    def require_expected_candidate(stage: str) -> None:
        if expected_manifest is None:
            return
        with registry_lock(paths.lock):
            if (
                not manifest_path.is_file()
                or manifest_path.read_bytes() != expected_manifest
            ):
                raise ValidationError(
                    f"Lean gate manifest changed concurrently {stage} for "
                    f"{entity_id}; retry from the winning live manifest"
                )

    try:
        require_expected_candidate("before focused attestation validation")
        if lock_existed:
            # Atomicity review is a planning transaction: it freezes the
            # selected Gate, its exact dependency ids, basis hashes, and
            # WORKCARD signature, but it must not recursively adopt every
            # live implementation detail below those dependencies.  Large
            # concurrent projects routinely have still-planned descendants
            # whose semantic outputs are intentionally not materialized yet.
            # Treating attestation as an executable-closure migration makes a
            # legitimate leaf review depend on unrelated downstream registry
            # debt.  Kernelization claim/build remains fail-closed on those
            # dependencies and their receipts.
            upgraded = upgrade_legacy_lean_plan_for_claims(
                paths,
                [entity_id],
                planning_entity_ids=[entity_id],
                # The caller is publishing one proof-equivalent governance
                # refresh.  Rendering all generated views here used to rerun
                # admission for every structurally-ready gate while holding
                # the global registry lock.  `work next` now owns its own
                # lock-consistent lazy frontier, and ordinary coverage/status
                # commands remain the explicit generated-view refresh path.
                # Focused attestation publishes only the selected contract.
                # Recomputing every coverage row while holding the registry
                # lock serializes unrelated workers for minutes on large DAGs.
                # `work next` and explicit coverage/status commands already
                # derive their own lock-consistent live frontier.
                refresh_coverage=False,
                expected_manifest_sha256s=(
                    {entity_id: sha256_bytes(expected_manifest)}
                    if expected_manifest is not None
                    else None
                ),
            )
            upgraded_lock_bytes = canonical_bytes(upgraded)
            upgraded_frozen_at = str(upgraded.get("frozen_at", ""))
            require_expected_candidate("while refreshing its frozen claim scope")
            contracts = upgraded.get("entity_contracts")
            if not isinstance(contracts, dict) or entity_id not in contracts:
                blockers = upgraded.get("claim_scope_blockers")
                blocker = blockers.get(entity_id) if isinstance(blockers, dict) else None
                raise ValidationError(
                    f"focused claim scope could not include {entity_id}"
                    + (f": {blocker}" if blocker else "")
                )
            if metadata_only_attestation_refresh:
                # The manifest contract, exact dependency ids, semantic
                # fingerprint, basis and every build input are unchanged.
                # Revalidating the newly signed attestation plus publishing
                # that exact candidate contract is sufficient; a focused Lean
                # parser scan here made an otherwise metadata-only CAS take
                # minutes and enlarged the concurrent-write/timeout window.
                report = None
            else:
                unit_dir = manifest_path.parent
                focus_paths = {
                    project_relative(paths.root, path).replace("\\", "/")
                    for path in unit_dir.rglob("*.lean")
                }
                report = scan_lean_graph(
                    paths,
                    focus_paths=focus_paths,
                    focus_entity_id=entity_id,
                )
        else:
            report = scan_lean_graph(paths)
        require_expected_candidate("during focused semantic validation")
        if metadata_only_attestation_refresh and expected_manifest is not None:
            candidate_payload = json.loads(expected_manifest.decode("utf-8"))
            if (
                not isinstance(candidate_payload, dict)
                or validate_atomicity_attestation(candidate_payload) is None
            ):
                raise ValidationError(
                    f"candidate atomicity attestation is invalid for {entity_id}"
                )
        else:
            entity = next(
                (
                    row
                    for row in report.payload["semantic_entities"]
                    if row["entity_id"] == entity_id
                ),
                None,
            )
            if entity is None or entity.get("adversarial_atomicity_attestation") is None:
                relevant = [
                    error
                    for error in report.errors
                    if entity_id in error or "invalid Lean semantic component registry" in error
                ]
                raise ValidationError(
                    "entity did not survive focused semantic validation"
                    + ("\n- " + "\n- ".join(relevant) if relevant else "")
                )
        if expected_manifest is not None and lock_existed:
            with registry_lock(paths.lock):
                if (
                    not manifest_path.is_file()
                    or manifest_path.read_bytes() != expected_manifest
                ):
                    raise ValidationError(
                        "Lean gate manifest changed concurrently before publishing "
                        f"the attestation result for {entity_id}; retry from the winning "
                        "live manifest"
                    )
                final_lock = load_json(config.plan_lock_path)
                final_contracts = (
                    final_lock.get("entity_contracts")
                    if isinstance(final_lock, dict)
                    else None
                )
                final_contract = (
                    final_contracts.get(entity_id)
                    if isinstance(final_contracts, dict)
                    else None
                )
                if not isinstance(final_contract, dict) or final_contract.get(
                    "manifest_sha256"
                ) != sha256_bytes(expected_manifest):
                    raise ValidationError(
                        "focused attestation validation did not freeze the exact "
                        f"candidate manifest for {entity_id}"
                    )
    except Exception as validation_exc:
        # A failed focused review must not erase ownership acquired after the
        # review began.  Older code restored the entire pre-transaction claims
        # file without a lock, deleting concurrent claims and heartbeats.  Roll
        # back only rows that this exact compatibility generation migrated;
        # preserve every newly created, renewed, released, or otherwise changed
        # claim.  Likewise, restore the prior plan only while the live lock is
        # still the exact generation produced by this transaction.
        compatible_winner_sha256: str | None = None
        with registry_lock(paths.lock):
            writes: dict[Path, bytes] = {}
            candidate_still_current = bool(
                expected_manifest is None
                or (
                    manifest_path.is_file()
                    and manifest_path.read_bytes() == expected_manifest
                )
            )
            # Roll back only the exact candidate written by this transaction;
            # never overwrite a newer concurrent proofreading edit.
            if candidate_still_current:
                writes[manifest_path] = original_manifest
            if (
                registry_path is not None
                and original_registry is not None
                and (
                    expected_registry is None
                    or (
                        registry_path.is_file()
                        and registry_path.read_bytes() == expected_registry
                    )
                )
            ):
                writes[registry_path] = original_registry
            if (
                original_lock is not None
                and upgraded_lock_bytes is not None
                and candidate_still_current
                and config.plan_lock_path.is_file()
                and config.plan_lock_path.read_bytes() == upgraded_lock_bytes
            ):
                writes[config.plan_lock_path] = original_lock
            elif (
                upgraded_lock_bytes is not None
                and not candidate_still_current
                and config.plan_lock_path.is_file()
                and config.plan_lock_path.read_bytes() == upgraded_lock_bytes
                and manifest_path.is_file()
            ):
                # A second reviewer may have published a winner after this
                # transaction upgraded the lock. Reconcile only a strictly
                # valid winner whose non-attestation contract is identical;
                # the exact winner SHA is checked again inside the upgrade
                # lock below, so semantic changes are never adopted here.
                try:
                    winner_payload = load_json(manifest_path)
                    candidate_payload = (
                        json.loads(expected_manifest.decode("utf-8"))
                        if expected_manifest is not None
                        else json.loads(original_manifest.decode("utf-8"))
                    )
                    if (
                        isinstance(winner_payload, dict)
                        and isinstance(candidate_payload, dict)
                        and validate_atomicity_attestation(winner_payload) is not None
                        and _manifest_contract_sha256(winner_payload)
                        == _manifest_contract_sha256(candidate_payload)
                    ):
                        compatible_winner_sha256 = sha256_file(manifest_path)
                except (
                    UnicodeDecodeError,
                    json.JSONDecodeError,
                    OSError,
                    ValidationError,
                ):
                    compatible_winner_sha256 = None
            if (
                candidate_still_current
                and original_claims is not None
                and config.entity_claims_path.is_file()
            ):
                before = json.loads(original_claims.decode("utf-8"))
                current = load_json(config.entity_claims_path)
                before_rows = before.get("claims", {})
                current_rows = current.get("claims", {})
                if isinstance(before_rows, dict) and isinstance(current_rows, dict):
                    merged_rows = dict(current_rows)
                    for key in sorted(set(before_rows) & set(current_rows)):
                        old_row = before_rows[key]
                        live_row = current_rows[key]
                        if not isinstance(old_row, dict) or not isinstance(live_row, dict):
                            continue
                        same_identity = all(
                            old_row.get(field) == live_row.get(field)
                            for field in (
                                "entity_id",
                                "agent_id",
                                "action_id",
                                "mode",
                                "started_at",
                            )
                        )
                        if (
                            same_identity
                            and upgraded_frozen_at
                            and live_row.get("compatibility_migrated_at")
                            == upgraded_frozen_at
                        ):
                            merged_rows[key] = old_row
                    if merged_rows != current_rows:
                        writes[config.entity_claims_path] = canonical_bytes(
                            {"schema_version": 1, "claims": dict(sorted(merged_rows.items()))}
                        )
            if writes:
                atomic_write_batch(writes)
        if compatible_winner_sha256 is not None:
            try:
                upgrade_legacy_lean_plan_for_claims(
                    paths,
                    [entity_id],
                    planning_entity_ids=[entity_id],
                    refresh_coverage=False,
                    expected_manifest_sha256s={
                        entity_id: compatible_winner_sha256
                    },
                )
            except Exception as repair_exc:
                raise ValidationError(
                    f"{validation_exc}; concurrent attestation winner could not be "
                    f"reconciled atomically: {repair_exc}"
                ) from validation_exc
        raise


def _cmd_lean_component_rebind_declaration(args: argparse.Namespace) -> int:
    paths = _project(args)
    old_declaration = str(args.old_declaration).strip()
    new_declaration = str(args.new_declaration).strip()
    matches = _fresh_lean_declaration_matches(
        paths, {old_declaration, new_declaration}
    )
    old_matches = matches.get(old_declaration, [])
    new_matches = matches.get(new_declaration, [])
    if len(new_matches) != 1:
        raise ValidationError(
            f"new exact declaration must resolve uniquely: {new_declaration}; "
            f"found {len(new_matches)}"
        )
    declaration = new_matches[0]
    result = rebind_lean_semantic_component_declaration(
        paths,
        entity_id=args.entity,
        agent_id=args.agent_id,
        error_id=args.error_id,
        component_id=args.component_id,
        old_declaration=old_declaration,
        new_declaration=new_declaration,
        source_path=str(args.source).replace("\\", "/"),
        source_sha256=str(args.source_sha256).lower(),
        declaration_sha256=str(args.declaration_sha256).lower(),
        old_match_count=len(old_matches),
        new_match_count=len(new_matches),
        parsed_source_path=str(declaration.get("_source_path", "")),
        parsed_source_sha256=str(declaration.get("_source_sha256", "")).lower(),
        parsed_declaration_sha256=sha256_bytes(
            str(declaration.get("text", "")).encode("utf-8")
        ),
        parsed_declaration_kind=str(declaration.get("kind", "")),
    )
    print(
        f"rebound Lean semantic component declaration {result['component_id']}: "
        f"{result['old_declaration']} -> {result['new_declaration']}; "
        f"source={result['source_path']}@{result['source_sha256']}; "
        f"declaration_sha256={result['declaration_sha256']}; "
        f"consumers={result['consumer_count']}; "
        f"active_claims_migrated={len(result['migrated_claim_keys'])}"
    )
    return 0


def _cmd_lean_component_refresh(args: argparse.Namespace) -> int:
    """Refresh only the parser-bound hash of one existing Lean component.

    This is an explicit acknowledgement that the declaration body changed.
    The semantic id, fully-qualified declaration name, prose definition, and
    roles remain immutable; a renamed or missing declaration still fails
    closed.
    """

    paths = _project(args)
    config = _load_config(paths)
    registry = load_json(config.semantic_components_path)
    components = registry.get("components") if isinstance(registry, dict) else None
    if not isinstance(components, list):
        raise ValidationError("invalid semantic component registry")
    matches = [
        row
        for row in components
        if isinstance(row, dict) and row.get("id") == args.component_id
    ]
    if len(matches) != 1:
        raise ValidationError(
            f"expected exactly one semantic component {args.component_id}, found {len(matches)}"
        )
    component = matches[0]
    if component.get("evidence_kind") != "lean-definition":
        raise ValidationError(
            f"semantic component {args.component_id} is not Lean-definition backed"
        )
    declaration_name = str(component.get("declaration", "")).strip()
    declaration = _cached_lean_declaration(paths, declaration_name)
    kind = str(declaration.get("kind", ""))
    if kind not in SEMANTIC_COMPONENT_DECLARATION_KINDS:
        raise ValidationError(
            f"semantic component {args.component_id} now resolves to {kind or 'unknown'}"
        )
    refreshed = sha256_bytes(str(declaration.get("text", "")).encode("utf-8"))
    previous = str(component.get("declaration_sha256", ""))
    if previous == refreshed:
        print(
            f"kept Lean semantic component hash {args.component_id} -> {declaration_name}; "
            f"sha256={refreshed}"
        )
        return 0
    with registry_lock(paths.lock):
        current = load_json(config.semantic_components_path)
        current_components = current.get("components") if isinstance(current, dict) else None
        if not isinstance(current_components, list):
            raise ValidationError("invalid semantic component registry")
        current_matches = [
            row
            for row in current_components
            if isinstance(row, dict) and row.get("id") == args.component_id
        ]
        if len(current_matches) != 1 or current_matches[0] != component:
            raise ValidationError(
                f"semantic component {args.component_id} changed concurrently; retry from live state"
            )
        current_matches[0]["declaration_sha256"] = refreshed
        atomic_write_batch({config.semantic_components_path: canonical_bytes(current)})
    synchronized, blocked = _sync_component_consumer_scopes(
        paths, config, {args.component_id}
    )
    print(
        f"refreshed Lean semantic component hash {args.component_id} -> {declaration_name}; "
        f"{previous or '<missing>'} -> {refreshed}; "
        f"scoped_plan_synced={synchronized}; scoped_plan_blocked={blocked}"
    )
    return 0


def _json_contains_exact_string(value: Any, needle: str) -> bool:
    """Return whether a JSON value contains one exact string leaf.

    Semantic component ids occur in several contract fields (the target
    profile, assembly-basis rows, proof recipes, and planned outputs).  A safe
    retirement command must inspect all of them instead of maintaining a
    fragile list of currently known field names.
    """

    if isinstance(value, str):
        return value == needle or value == f"component:{needle}"
    if isinstance(value, list):
        return any(_json_contains_exact_string(item, needle) for item in value)
    if isinstance(value, dict):
        return any(_json_contains_exact_string(item, needle) for item in value.values())
    return False


def _sync_component_consumer_scopes(
    paths: ProjectPaths,
    config: Any,
    component_ids: set[str],
) -> tuple[int, int]:
    """Reconcile frozen contracts for the exact live consumers of components.

    Component registration used to end with a human instruction to refreeze,
    leaving the registry, plan lock, status, claims, and generated coverage in
    different generations.  The component command already knows which ids it
    changed, so it can cheaply discover their JSON-level consumers and run the
    existing claim-scoped compatibility transaction.  No unrelated manifest or
    Lean source is scanned, and semantic/attestation blockers remain fail-closed.
    """

    if not component_ids or not config.plan_lock_path.is_file():
        return 0, 0
    consumer_ids: set[str] = set()
    if config.gate_units_root.is_dir():
        for manifest_path in sorted(
            config.gate_units_root.rglob(config.gate_manifest_name)
        ):
            try:
                manifest = load_json(manifest_path)
            except (OSError, json.JSONDecodeError, ValidationError):
                # A concurrently drafted sibling is outside this exact
                # component closure and must not block scoped reconciliation.
                continue
            if not isinstance(manifest, dict):
                continue
            if any(
                _json_contains_exact_string(manifest, component_id)
                for component_id in component_ids
            ):
                entity_id = manifest.get("entity_id")
                if isinstance(entity_id, str) and entity_id:
                    consumer_ids.add(entity_id)
    if not consumer_ids:
        return 0, 0
    coverage = lean_work_coverage(paths)
    coverage_index = {
        row["entity_id"]: row
        for row in coverage.get("entities", [])
        if isinstance(row, dict) and isinstance(row.get("entity_id"), str)
    }
    safe_consumer_ids = {
        entity_id
        for entity_id in consumer_ids
        if (
            coverage_index.get(entity_id, {}).get("state") == "open"
            and not coverage_index.get(entity_id, {}).get("effective_agent_ids")
        )
    }
    protected_count = len(consumer_ids - safe_consumer_ids)
    # A component payload may have many live consumers that belong to a future
    # generation.  They must not make a registry write fail after the write has
    # already committed, nor may they be silently adopted into a legacy frozen
    # plan.  Reconcile only consumers already admitted to the compatibility
    # generation; report the rest as blocked ambient work.
    try:
        lock = load_json(config.plan_lock_path)
    except (OSError, json.JSONDecodeError, ValidationError):
        return 0, protected_count + len(safe_consumer_ids)
    frozen_ids = set()
    if isinstance(lock, dict):
        contracts = lock.get("entity_contracts", {})
        if isinstance(contracts, dict):
            frozen_ids.update(
                entity_id for entity_id in contracts if isinstance(entity_id, str)
            )
        legacy_ids = lock.get("compatibility_legacy_entity_ids", [])
        if isinstance(legacy_ids, list):
            frozen_ids.update(
                entity_id for entity_id in legacy_ids if isinstance(entity_id, str)
            )
    admitted_consumer_ids = safe_consumer_ids & frozen_ids
    protected_count += len(safe_consumer_ids - admitted_consumer_ids)
    safe_consumer_ids = admitted_consumer_ids
    if not safe_consumer_ids:
        return 0, protected_count
    upgraded = upgrade_legacy_lean_plan_for_claims(paths, sorted(safe_consumer_ids))
    blockers = upgraded.get("explicit_claim_scope_blockers", {})
    blocked_ids = set(blockers) if isinstance(blockers, dict) else set()
    return len(safe_consumer_ids - blocked_ids), protected_count + len(blocked_ids)


def _cmd_lean_component_remove(args: argparse.Namespace) -> int:
    """Retire one semantic component only after proving it has no consumers."""

    paths = _project(args)
    config = _load_config(paths)
    with registry_lock(paths.lock):
        registry = load_json(config.semantic_components_path)
        components = registry.get("components") if isinstance(registry, dict) else None
        if not isinstance(components, list):
            raise ValidationError("invalid semantic component registry")
        matches = [
            row
            for row in components
            if isinstance(row, dict) and row.get("id") == args.component_id
        ]
        if len(matches) != 1:
            raise ValidationError(
                f"expected exactly one semantic component {args.component_id}, "
                f"found {len(matches)}"
            )

        consumers: list[str] = []
        if config.gate_units_root.is_dir():
            for manifest_path in sorted(
                config.gate_units_root.rglob(config.gate_manifest_name)
            ):
                try:
                    manifest = load_json(manifest_path)
                except (ValidationError, OSError, json.JSONDecodeError) as exc:
                    raise ValidationError(
                        "cannot prove semantic component is unreferenced while gate "
                        f"manifest is unreadable: {project_relative(paths.root, manifest_path)}: {exc}"
                    ) from exc
                if _json_contains_exact_string(manifest, args.component_id):
                    consumers.append(
                        project_relative(paths.root, manifest_path).replace("\\", "/")
                    )
        for row in components:
            if row is matches[0] or not isinstance(row, dict):
                continue
            if _json_contains_exact_string(
                row.get("dependency_component_ids", []), args.component_id
            ):
                consumers.append(f"semantic-component:{row.get('id', '<malformed>')}")
        if consumers:
            raise ValidationError(
                f"semantic component {args.component_id} is still referenced by: "
                + ", ".join(sorted(set(consumers)))
            )

        snapshot = canonical_bytes(registry)
        current = load_json(config.semantic_components_path)
        if canonical_bytes(current) != snapshot:
            raise ValidationError(
                f"semantic component registry changed concurrently while retiring "
                f"{args.component_id}; retry from live state"
            )
        registry["components"] = [row for row in components if row is not matches[0]]
        atomic_write_batch({config.semantic_components_path: canonical_bytes(registry)})
    print(
        f"removed unreferenced semantic component {args.component_id}; "
        "refreeze the semantic plan"
    )
    return 0


def _cmd_lean_attest(args: argparse.Namespace) -> int:
    paths = _project(args)
    config = _load_config(paths)
    review_policy = independent_review_policy(paths.config.get("policy", {}))
    if review_policy["enabled"] and not args.agent_id:
        raise ValidationError(
            "default independent review policy requires --agent-id so the "
            "review record is bound to a declared reviewer distinct from the "
            "implementation or verification owner"
        )
    unit_dir = _entity_unit_dir_from_manifest(paths, config, args.entity)
    manifest_path = unit_dir / config.gate_manifest_name
    original = manifest_path.read_bytes()
    manifest = load_json(manifest_path)
    if not isinstance(manifest, dict):
        raise ValidationError("Lean gate manifest must be a JSON object")
    if manifest.get("gate_kind") == "expansion" and args.agent_id:
        result = publish_lean_expansion_contract_review(
            paths,
            entity_id=args.entity,
            agent_id=args.agent_id,
            reviewer=args.reviewer,
            manifest_path=manifest_path,
            original_manifest=original,
            fresh_agent_simulation=args.fresh_agent_simulation,
            failure_probe=args.failure_probe,
            black_box_audit=args.black_box_audit,
        )
        print(
            f"signed independent expansion correction review for {args.entity}; "
            "the Gate remains non-execution-ready and quarantined"
        )
        print(
            f"OWNER-HANDBACK {args.entity} "
            f"agent={result['continuation_owner_agent_id']} mode=correction; "
            f"independent-reviewer={args.agent_id} released=true"
        )
        return 0
    review_files = sorted(
        (
            path
            for path in unit_dir.glob("*.md")
            if "review" in path.name.casefold()
        ),
        key=lambda path: (path.stat().st_mtime_ns, path.name.casefold()),
    )
    gate_local_review_text = (
        review_files[-1].read_text(encoding="utf-8") if review_files else None
    )
    validate_atomicity_review_is_affirmative(
        fresh_agent_simulation=args.fresh_agent_simulation,
        failure_probe=args.failure_probe,
        black_box_audit=args.black_box_audit,
        gate_local_review_text=gate_local_review_text,
    )
    manifest.pop("adversarial_atomicity_attestation", None)
    manifest["adversarial_atomicity_attestation"] = build_atomicity_attestation(
        manifest,
        reviewer=args.reviewer,
        reviewed_at_utc=utc_now(),
        fresh_agent_simulation=args.fresh_agent_simulation,
        failure_probe=args.failure_probe,
        black_box_audit=args.black_box_audit,
    )
    candidate = canonical_bytes(manifest)
    if args.agent_id:
        result = publish_lean_entity_attestation(
            paths,
            entity_id=args.entity,
            agent_id=args.agent_id,
            manifest_path=manifest_path,
            original_manifest=original,
            candidate_manifest=candidate,
        )
        print(
            f"signed adversarial atomicity attestation for {args.entity}; "
            "its focused claim scope is current"
        )
        if result.get("released_for_correction_resolution"):
            print(
                f"OWNER-HANDBACK {args.entity} "
                f"agent={result['continuation_owner_agent_id']} mode=correction; "
                f"independent-reviewer={args.agent_id} released=true"
            )
        elif result.get("released_after_independent_review"):
            print(
                f"OWNER-RELEASED {args.entity} declared-reviewer={args.agent_id}; "
                "a distinct declared implementation owner may claim kernelization"
            )
        elif result.get("released_while_waiting_for_dependencies"):
            print(
                f"OWNER-CONTEXT-PARKED {args.entity} "
                f"agent={result['continuation_owner_agent_id']}; "
                "direct-claim-released=true; resumes automatically when children close"
            )
        elif result["advanced"]:
            print(
                f"OWNER-ADVANCED {args.entity} agent={args.agent_id} "
                "mode=kernelization"
            )
        else:
            print(
                f"OWNER-RETAINED {args.entity} agent={args.agent_id} "
                f"mode={result['mode']}"
            )
            if result["blockers"]:
                print("REVIEW-BLOCKERS: " + "; ".join(result["blockers"]))
        return 0
    with registry_lock(paths.lock):
        if manifest_path.read_bytes() != original:
            raise ValidationError(
                f"Lean gate manifest changed concurrently before attesting {args.entity}; retry"
            )
        atomic_write_batch({manifest_path: candidate})
    try:
        _validate_attestation_in_current_scope(
            paths,
            config,
            entity_id=args.entity,
            manifest_path=manifest_path,
            original_manifest=original,
            expected_manifest=candidate,
        )
    except Exception as exc:
        raise ValidationError(
            "atomicity attestation refused by machine evidence closure:\n- " + str(exc)
        ) from exc
    print(
        f"signed adversarial atomicity attestation for {args.entity}; "
        "its focused claim scope is current"
    )
    return 0


def _structural_lean_errors(errors: list[str]) -> list[str]:
    """Return graph/plan errors while leaving source lint to focused builds."""
    return [
        error
        for error in errors
        if "syntax optimization violation" not in error
    ]


def _cmd_lean_migrate_schema3(args: argparse.Namespace) -> int:
    """Fail-closed migration: every legacy executable claim becomes expansion."""

    paths = _project(args)
    config = _load_config(paths)
    registry = load_json(config.semantic_components_path)
    components = registry.get("components") if isinstance(registry, dict) else None
    if not isinstance(components, list):
        raise ValidationError("Lean semantic component registry is malformed")
    component_by_definition = {
        (row.get("reference_id"), row.get("definition")): row.get("id")
        for row in components
        if isinstance(row, dict) and row.get("evidence_kind") == "reference-definition"
    }
    writes: dict[Path, bytes] = {}
    migrated = 0
    demoted = 0
    for manifest_path in sorted(config.gate_units_root.rglob(config.gate_manifest_name)):
        manifest = load_json(manifest_path)
        if not isinstance(manifest, dict):
            raise ValidationError(f"Lean gate manifest is not an object: {manifest_path}")
        if manifest.get("schema_version") == 3:
            continue
        if manifest.get("schema_version") != 2:
            raise ValidationError(f"unsupported Lean gate manifest schema: {manifest_path}")
        entity_id = str(manifest.get("entity_id", ""))
        definition = manifest.get("mathematical_definition")
        profile = definition.get("semantic_profile") if isinstance(definition, dict) else None
        reference_id = manifest.get("semantic_reference_id")
        statement = definition.get("statement") if isinstance(definition, dict) else None
        if not isinstance(profile, dict) or not isinstance(reference_id, str) or not isinstance(statement, str):
            raise ValidationError(f"legacy manifest lacks exact semantic definition: {manifest_path}")
        component_key = (reference_id, statement.strip())
        component_id = component_by_definition.get(component_key)
        if component_id is None:
            suffix = re.sub(r"[^A-Z0-9]+", "-", entity_id.upper()).strip("-")
            component_id = f"SEM-PLANNED-{suffix}"
            if any(row.get("id") == component_id for row in components if isinstance(row, dict)):
                raise ValidationError(f"semantic component id collision: {component_id}")
            components.append(
                {
                    "id": component_id,
                    "evidence_kind": "reference-definition",
                    "reference_id": reference_id,
                    "definition": statement.strip(),
                    "roles": ["normalization", "object", "scope"],
                }
            )
            component_by_definition[component_key] = component_id
        profile["component_ids"] = {
            "normalization": component_id,
            "object": component_id,
            "scope": component_id,
        }
        old_kind = manifest.get("gate_kind")
        if old_kind != "expansion":
            recipe = manifest.get("proof_contract", {}).get("recipe", [])
            actions = []
            for number, step in enumerate(recipe if isinstance(recipe, list) else []):
                if not isinstance(step, dict):
                    continue
                step_id = str(step.get("id", f"STEP-{number + 1}"))
                uses = ", ".join(str(item) for item in step.get("uses", []))
                conditions = step.get("side_conditions", [])
                actions.append(
                    {
                        "id": "EXPAND-" + re.sub(r"[^A-Za-z0-9-]+", "-", step_id),
                        "question": (
                            "Expose every mathematical subgoal needed to perform the exact transformation: "
                            f"{step.get('transformation', step.get('operation', 'legacy step'))}. "
                            f"The declared inputs were [{uses}] and side conditions were {conditions}."
                        ),
                        "reference_id": str(step.get("reference_id", reference_id)),
                        "expected_children": (
                            "atomic child gates for each theorem, transport, side condition, and exact "
                            "variable map not already supplied by the retained known dependencies"
                        ),
                        "completion_evidence": (
                            "machine-bound Lean semantic components, pinned theorem signatures, explicit "
                            "transports, and a fresh-agent-attested mechanical replacement recipe"
                        ),
                    }
                )
            if not actions:
                actions.append(
                    {
                        "id": "EXPAND-LEGACY-CONTRACT",
                        "question": (
                            "Recursively decompose the exact pinned statement into workcard-only atomic "
                            "children without changing its object, scope, or normalization."
                        ),
                        "reference_id": reference_id,
                        "expected_children": "the complete exact child DAG required by the pinned proof",
                        "completion_evidence": (
                            "machine-bound components and fresh-agent-attested recipes for every child"
                        ),
                    }
                )
            manifest["gate_kind"] = "expansion"
            manifest["assembly_basis"] = []
            proof_contract = manifest["proof_contract"]
            proof_contract["decomposition_complete"] = False
            proof_contract.pop("recipe", None)
            manifest["expansion_contract"] = {
                "completion_rule": (
                    "Preserve the known dependency DAG and replace every unresolved action below by "
                    "machine-closed child gates; upgrade this parent only when its assembly is mechanical."
                ),
                "unresolved_actions": actions,
            }
            demoted += 1
        manifest.pop("adversarial_atomicity_attestation", None)
        manifest["schema_version"] = 3
        writes[manifest_path] = canonical_bytes(manifest)
        migrated += 1
    components.sort(key=lambda row: str(row.get("id", "")))
    writes[config.semantic_components_path] = canonical_bytes(registry)
    if config.plan_lock_path.is_file():
        config.plan_lock_path.unlink()
    atomic_write_batch(writes)
    report = scan_lean_graph(paths)
    structural = _structural_lean_errors(report.errors)
    if structural:
        raise ValidationError(
            "schema-3 migration produced an invalid semantic graph:\n- "
            + "\n- ".join(structural)
        )
    write_lean_graph(paths, report)
    print(
        f"migrated {migrated} manifests to schema 3; demoted {demoted} unverified "
        "execution claims to recursive expansion"
    )
    return 0


def _cmd_lean_scan(args: argparse.Namespace) -> int:
    paths = _project(args)
    report = scan_lean_graph(paths, staged_only=args.staged)
    write_lean_graph(paths, report)
    for error in report.errors:
        print(f"FAIL: {error}")
    for warning in report.warnings:
        print(f"WARN: {warning}")
    summary = report.payload["summary"]
    print(
        f"scanned {summary['module_count']} Lean modules, "
        f"{summary['gate_count']} gates, {summary['orphan_module_count']} orphans"
    )
    return 0


def _cmd_lean_check(args: argparse.Namespace) -> int:
    _run_lean_development_gate(_project(args), staged_only=args.staged)
    return 0


def _cmd_lean_hook(args: argparse.Namespace) -> int:
    hook = install_pre_commit_hook(_project(args))
    print(f"installed Lean graph pre-commit hook: {hook}")
    return 0


def _cmd_lean_compiler_hook(args: argparse.Namespace) -> int:
    hook = install_compiler_hook()
    print(f"installed user-level Lean/Lake preflight guard: {hook}")
    print("restart shells so the updated user PATH is inherited")
    return 0


def _lean_agent_id(args: argparse.Namespace) -> str:
    value = getattr(args, "agent_id", None) or os.environ.get("PROOF_ENGINE_AGENT_ID")
    if not isinstance(value, str) or not value.strip():
        raise ValidationError(
            "agent identity is required; pass --agent-id or set PROOF_ENGINE_AGENT_ID"
        )
    return value.strip()


def _cmd_lean_work_claim(args: argparse.Namespace) -> int:
    paths = _project(args)
    agent_id = _lean_agent_id(args)
    claim_started_at = _begin_lean_claim_reservation(
        paths, entity_id=args.entity, agent_id=agent_id, mode=args.mode
    )
    try:
        row = claim_lean_entity(
            paths,
            entity_id=args.entity,
            action_id=args.action,
            agent_id=agent_id,
            mode=args.mode,
            lease_minutes=args.lease_minutes,
            decomposition_entity_prefixes=args.entity_prefix,
            decomposition_folder_prefixes=args.folder_prefix,
            rebase_live_decomposition_contract=args.rebase_live_contract,
            allow_parallel_claim=args.allow_parallel_claim,
            parallel_claim_reason=args.parallel_reason,
        )
        _validated_claim_reservation_entity_id(
            row, requested_entity_id=args.entity
        )
    finally:
        _finish_lean_claim_reservation(
            paths,
            entity_id=args.entity,
            agent_id=agent_id,
            claim_started_at=claim_started_at,
        )
    target = _claim_target_text(row)
    print(
        f"claimed Lean work node {target}: agent={row['agent_id']}, "
        f"mode={row['mode']}, started={row['started_at']}, expires={row['expires_at']}"
    )
    advice = cached_lean_gate_reuse_advice(paths, entity_id=args.entity)
    if advice["exact"]:
        print(
            "REUSE-EXACT "
            + ",".join(candidate["entity_id"] for candidate in advice["exact"])
            + "; do not duplicate this Gate target"
        )
    elif advice["semantic"] or advice["existing_evidence"]:
        if advice["semantic"]:
            print(
                "REUSE-REVIEW gates="
                + ",".join(
                    candidate["entity_id"] for candidate in advice["semantic"][:3]
                )
                + "; reuse directly only after exact transport review"
            )
        if advice["existing_evidence"]:
            print(
                "REUSE-REVIEW declarations="
                + ",".join(
                    candidate["declaration"]
                    for candidate in advice["existing_evidence"][:3]
                )
                + "; bind existing evidence before translating it again"
            )
    for action in advice["expansion_actions"]:
        candidates = action.get("candidates", [])
        print(
            f"EXPANSION-REUSE {action.get('action_id')} "
            f"already-wired={str(action.get('expected_children_fully_wired') is True).lower()} "
            "candidates="
            + ",".join(
                candidate["entity_id"]
                for candidate in candidates[:3]
                if isinstance(candidate, dict)
                and isinstance(candidate.get("entity_id"), str)
            )
            + "; reuse/shared Gate review precedes new child creation"
        )
    return 0


def _cmd_lean_work_escalate(args: argparse.Namespace) -> int:
    agent_id = _lean_agent_id(args)
    paths = _project(args)
    correction_chain_scope_blocker: str | None = None
    correction_chain_plan_sha256: str | None = None
    matching_claims = [
        claim
        for claim in active_lean_entity_claims(paths)
        if claim.get("entity_id") == args.entity
        and claim.get("agent_id") == agent_id
    ]
    if (
        args.kind == "contract-error"
        and len(matching_claims) == 1
        and matching_claims[0].get("mode") == "correction"
    ):
        upgraded = upgrade_legacy_lean_plan_for_claims(
            paths,
            [args.entity],
            refresh_coverage=False,
        )
        blockers = upgraded.get("explicit_claim_scope_blockers")
        blocker = blockers.get(args.entity) if isinstance(blockers, dict) else None
        if not isinstance(blocker, str) or not blocker.strip():
            if (
                not isinstance(args.reviewer_id, str)
                or not args.reviewer_id.strip()
                or args.reviewer_id.strip() == agent_id
            ):
                raise ValidationError(
                    "correction-chain advance requires focused reconcile to expose "
                    "a new first blocker or an independent reviewer after exact "
                    "prior contract progress"
                )
            correction_chain_scope_blocker = (
                INDEPENDENT_REVIEW_CORRECTION_CHAIN_BLOCKER
            )
        else:
            correction_chain_scope_blocker = blocker
        correction_chain_plan_sha256 = str(upgraded.get("plan_sha256", ""))
    row = flag_lean_contract_error(
        paths,
        entity_id=args.entity,
        error_id=args.error_id,
        finding=args.finding,
        required_correction=args.required_correction,
        evidence=args.evidence,
        reviewer_id=args.reviewer_id or agent_id,
        error_kind=args.kind,
        adopt_agent_id=agent_id,
        lease_minutes=args.lease_minutes,
        correction_chain_scope_blocker=correction_chain_scope_blocker,
        correction_chain_plan_sha256=correction_chain_plan_sha256,
    )
    print(
        f"escalated Lean work node {args.entity}: kind={args.kind}, "
        f"state=needs-correction, mode=correction, owner={agent_id}, "
        f"fingerprint={row['fingerprint']}"
    )
    if row.get("coverage_refresh_warning"):
        print(f"WARN: generated coverage refresh deferred: {row['coverage_refresh_warning']}")
    return 0


def _claim_target_text(row: dict[str, Any]) -> str:
    action_id = row.get("action_id")
    return row["entity_id"] if action_id is None else f"{row['entity_id']}#{action_id}"


def _cmd_lean_work_heartbeat(args: argparse.Namespace) -> int:
    row = heartbeat_lean_entity_claim(
        _project(args),
        entity_id=args.entity,
        action_id=args.action,
        agent_id=_lean_agent_id(args),
        lease_minutes=args.lease_minutes,
    )
    print(f"renewed Lean work node {_claim_target_text(row)} until {row['expires_at']}")
    return 0


def _cmd_lean_work_release(args: argparse.Namespace) -> int:
    agent_id = _lean_agent_id(args)
    milestone = release_lean_entity_claim(
        _project(args),
        entity_id=args.entity,
        action_id=args.action,
        agent_id=agent_id,
        message=args.message,
    )
    target = args.entity if args.action is None else f"{args.entity}#{args.action}"
    if milestone.get("context_parked") is True:
        print(
            f"OWNER-CONTEXT-PARKED {target} agent={agent_id}; "
            "direct-claim-released=true; delegated="
            + ",".join(milestone.get("delegated_entity_ids", []))
            + f"; git_milestone={milestone['commit']} "
            f"created={str(milestone['created_commit']).lower()}"
        )
    else:
        print(
            f"released Lean work node {target}: agent={agent_id}; "
            f"git_milestone={milestone['commit']} "
            f"created={str(milestone['created_commit']).lower()}"
        )
    return 0


def _cmd_lean_work_milestone(args: argparse.Namespace) -> int:
    agent_id = _lean_agent_id(args)
    milestone = milestone_lean_entity_claim(
        _project(args),
        entity_id=args.entity,
        action_id=args.action,
        agent_id=agent_id,
        message=args.message,
        runtime_hotfix_paths=args.runtime_hotfix_path,
    )
    target = args.entity if args.action is None else f"{args.entity}#{args.action}"
    print(
        f"sealed Lean work milestone {target}: agent={agent_id}; "
        f"commit={milestone['commit']} created={str(milestone['created_commit']).lower()}"
    )
    if milestone.get("runtime_hotfix_paths"):
        print(
            "runtime_hotfix_paths="
            + ",".join(milestone["runtime_hotfix_paths"])
        )
        print("runtime_git_root=" + milestone["runtime_git_root"])
        print("scope_paths=" + ",".join(milestone["scope_paths"]))
    return 0


def _cmd_lean_work_complete_decomposition(args: argparse.Namespace) -> int:
    result = complete_lean_entity_decomposition(
        _project(args),
        entity_id=args.entity,
        agent_id=_lean_agent_id(args),
        to_kind=args.to_kind,
        message=args.message,
    )
    milestone = result["git_milestone"]
    print(
        f"completed Lean decomposition {args.entity}: kind={result['gate_kind']}, "
        f"phase={result['lifecycle_phase']}, claim_released=false, "
        f"owner_advanced={result['owner_advanced_mode']}, "
        f"git_milestone={milestone['commit']}"
    )
    return 0


def _cmd_lean_work_complete_wiring(args: argparse.Namespace) -> int:
    result = complete_lean_parent_wiring(
        _project(args),
        entity_id=args.entity,
        agent_id=_lean_agent_id(args),
        resolve_listed_actions=args.resolve_listed_actions,
        message=args.message,
    )
    milestone = result["git_milestone"]
    print(
        f"completed Lean parent wiring {args.entity}: kind=composite, "
        f"phase={result['lifecycle_phase']}, claim_released=false, "
        f"owner_advanced={result['owner_advanced_mode']}, "
        f"git_milestone={milestone['commit']}"
    )
    return 0


def _cmd_lean_work_backfill_kernel_milestone(args: argparse.Namespace) -> int:
    agent_id = _lean_agent_id(args)
    milestone = backfill_kernel_git_milestone(
        _project(args),
        entity_id=args.entity,
        agent_id=agent_id,
        message=args.message,
    )
    print(
        f"backfilled kernel Git milestone {args.entity}: agent={agent_id}; "
        f"commit={milestone['commit']} created={str(milestone['created_commit']).lower()}"
    )
    return 0


def _cmd_lean_work_list(args: argparse.Namespace) -> int:
    paths = _project(args)
    coverage_path = paths.generated_dir / "lean-work-coverage.json"
    coverage = load_json(coverage_path) if coverage_path.is_file() else None
    if not isinstance(coverage, dict) or not isinstance(
        coverage.get("entities"), list
    ):
        coverage = lean_work_coverage(paths)
    now = datetime.now(timezone.utc)
    active_claims = active_lean_entity_claims(paths, now=now)
    claims_by_agent: dict[str, list[dict[str, Any]]] = {}
    for row in active_claims:
        claims_by_agent.setdefault(str(row["agent_id"]), []).append(row)
    duplicate_agents = {
        agent_id: rows
        for agent_id, rows in claims_by_agent.items()
        if len(rows) > 1
    }
    stale_rows = [
        row
        for row in active_claims
        if (
            now
            - datetime.fromisoformat(str(row["heartbeat_at"]))
            .astimezone(timezone.utc)
        ).total_seconds()
        >= 1800
    ]
    print(
        f"CLAIM-HEALTH active={len(active_claims)} agents={len(claims_by_agent)} "
        f"multi-owner-agents={len(duplicate_agents)} "
        f"heartbeat-stale-30m={len(stale_rows)}"
    )
    coverage_by_id = {
        row.get("entity_id"): row
        for row in coverage["entities"]
        if isinstance(row, dict) and isinstance(row.get("entity_id"), str)
    }
    correction_claim_count = sum(
        row.get("mode") == "correction" for row in active_claims
    )
    correction_phase_counts = {
        "open": 0,
        "awaiting-review": 0,
        "reviewed-awaiting-resume": 0,
        "handoff-error": 0,
    }
    for entity_id in coverage["unclaimed_root_needs_correction_entity_ids"]:
        row = coverage_by_id.get(entity_id, {})
        handoff_state = row.get("correction_review_handoff_state")
        if row.get("correction_review_handoff_error"):
            correction_phase_counts["handoff-error"] += 1
        elif handoff_state == "awaiting-independent-review":
            correction_phase_counts["awaiting-review"] += 1
        elif handoff_state == "independently-attested":
            correction_phase_counts["reviewed-awaiting-resume"] += 1
        else:
            correction_phase_counts["open"] += 1
    expansion_rows = [
        row
        for row in coverage["entities"]
        if isinstance(row, dict)
        and row.get("root_reachable") is True
        and row.get("gate_kind") == "expansion"
    ]
    active_decomposition_ids = {
        row.get("entity_id")
        for row in active_claims
        if row.get("mode") in {"decomposition", "expansion"}
    }
    print(
        "CORRECTION-HEALTH "
        f"active={correction_claim_count} "
        f"open={correction_phase_counts['open']} "
        f"awaiting-review={correction_phase_counts['awaiting-review']} "
        "reviewed-awaiting-resume="
        f"{correction_phase_counts['reviewed-awaiting-resume']} "
        f"handoff-error={correction_phase_counts['handoff-error']}"
    )
    print(
        "DECOMPOSITION-HEALTH "
        f"root-expansions={len(expansion_rows)} "
        "active="
        f"{sum(row.get('entity_id') in active_decomposition_ids for row in expansion_rows)} "
        "unclaimed="
        f"{sum(row.get('coverage_state') == 'unclaimed' for row in expansion_rows)}"
    )
    for entity_id in coverage["unclaimed_root_needs_correction_entity_ids"]:
        row = coverage_by_id.get(entity_id, {})
        handoff_state = row.get("correction_review_handoff_state")
        corrected_by = row.get("correction_review_handoff_corrected_by")
        if row.get("correction_review_handoff_error"):
            print(
                f"CORRECTION-HANDOFF-ERROR {entity_id} "
                f"owner={corrected_by or 'UNKNOWN'} "
                f"error={row['correction_review_handoff_error']}"
            )
        elif handoff_state == "awaiting-independent-review":
            print(
                f"CORRECTION-REVIEW-PENDING {entity_id} "
                f"corrected-by={corrected_by or 'UNKNOWN'}"
            )
        elif handoff_state == "independently-attested":
            print(
                f"CORRECTION-RESUME-PENDING {entity_id} "
                f"owner={corrected_by or 'UNKNOWN'}"
            )
        else:
            print(f"URGENT-CORRECTION {entity_id} owner=UNCLAIMED")
    for entity_id in coverage["unclaimed_dirty_entity_ids"]:
        print(f"DIRTY-UNCLAIMED {entity_id} owner=UNCLAIMED")
    for path in coverage["unregistered_dirty_gate_paths"]:
        print(f"DIRTY-UNREGISTERED {path} owner=UNCLAIMED")
    for agent_id, rows in sorted(duplicate_agents.items()):
        print(
            f"MULTI-CLAIM agent={agent_id} count={len(rows)} targets="
            + ",".join(str(row["claim_key"]) for row in rows)
        )
    for row in stale_rows:
        age_seconds = int(
            (
                now
                - datetime.fromisoformat(str(row["heartbeat_at"]))
                .astimezone(timezone.utc)
            ).total_seconds()
        )
        print(
            f"STALE-HEARTBEAT {row['claim_key']} agent={row['agent_id']} "
            f"mode={row['mode']} age={age_seconds}s"
        )
    for row in coverage.get("entities", []):
        continuity = row.get("owner_continuity") if isinstance(row, dict) else None
        if not isinstance(continuity, dict) or row.get("owner_continuity_active") is not True:
            continue
        print(
            f"CONTEXT-PARKED {row['entity_id']} "
            f"agent={continuity.get('owner_agent_id')} "
            f"phase={continuity.get('phase')} "
            f"owned-subtree={len(continuity.get('owned_subtree_entity_ids', []))} "
            f"expires={continuity.get('expires_at')}"
        )
    for row in active_claims:
        print(
            f"OCCUPIED {_claim_target_text(row)} agent={row['agent_id']} "
            f"mode={row['mode']} started={row['started_at']} "
            f"heartbeat={row['heartbeat_at']} expires={row['expires_at']}"
        )
    for row in _active_lean_next_reservations(
        _load_lean_next_reservations(paths), now=now
    ).values():
        print(
            f"SOFT-RESERVED {row['entity_id']} requester={row['requester_id']} "
            f"route={row['routing_class']} expires={row['expires_at']}"
        )
    return 0


def _cmd_lean_work_recover_host_restart(args: argparse.Namespace) -> int:
    if not args.confirm_all:
        raise ValidationError(
            "host restart recovery clears every claim; pass --confirm-all"
        )
    paths = _project(args)
    result = reset_lean_ownership_after_host_restart(
        paths, reason=args.reason
    )
    with registry_lock(_lean_next_reservations_lock_path(paths)):
        prior_reservations = _active_lean_next_reservations(
            _load_lean_next_reservations(paths), now=datetime.now(timezone.utc)
        )
        _write_lean_next_reservations(paths, {})
    for ephemeral in (
        paths.engine_dir / "cache" / "lean-coverage-background.json",
        paths.engine_dir / "cache" / "lean-coverage-background.lock.json",
    ):
        ephemeral.unlink(missing_ok=True)
    print(
        "HOST-RESTART-RECOVERY "
        f"id={result['recovery_id']} claims={result['claim_count']} "
        f"continuities={result['owner_continuity_count']} "
        f"correction-owners={result['correction_owner_count']} "
        f"soft-reservations={len(prior_reservations)} "
        f"audit={result['audit_path']}"
    )
    return 0


def _lean_metadata_plumbing_proposals(paths: ProjectPaths) -> dict[str, Any]:
    """Lint deterministic manifest/component plumbing without changing math."""

    config = _load_config(paths)
    registry = load_json_stable(config.semantic_components_path)
    component_rows = registry.get("components") if isinstance(registry, dict) else None
    if not isinstance(component_rows, list):
        raise ValidationError("Lean semantic component registry is malformed")
    components = {
        row.get("id"): row
        for row in component_rows
        if isinstance(row, dict) and isinstance(row.get("id"), str)
    }
    proposals: list[dict[str, Any]] = []

    def propose(
        *,
        entity_id: str,
        manifest: str,
        kind: str,
        field: str,
        current: Any,
        proposed: Any,
        safe: bool,
        reason: str,
    ) -> None:
        proposals.append(
            {
                "entity_id": entity_id,
                "manifest": manifest,
                "kind": kind,
                "field": field,
                "current": current,
                "proposed": proposed,
                "safe_metadata_only": safe,
                "reason": reason,
            }
        )

    for manifest_path in sorted(
        config.gate_units_root.rglob(config.gate_manifest_name)
    ):
        relative = project_relative(paths.root, manifest_path).replace("\\", "/")
        try:
            manifest = load_json_stable(manifest_path)
        except (ValidationError, OSError, json.JSONDecodeError) as exc:
            proposals.append(
                {
                    "entity_id": None,
                    "manifest": relative,
                    "kind": "malformed-manifest",
                    "field": None,
                    "current": None,
                    "proposed": None,
                    "safe_metadata_only": False,
                    "reason": str(exc),
                }
            )
            continue
        if not isinstance(manifest, dict):
            continue
        entity_id = manifest.get("entity_id")
        if not isinstance(entity_id, str) or not entity_id:
            continue
        dependencies = manifest.get("dependencies")
        if isinstance(dependencies, list) and all(
            isinstance(row, dict) and isinstance(row.get("entity_id"), str)
            for row in dependencies
        ):
            ordered = sorted(dependencies, key=lambda row: row["entity_id"])
            if dependencies != ordered:
                propose(
                    entity_id=entity_id,
                    manifest=relative,
                    kind="dependency-order",
                    field="dependencies",
                    current=[row["entity_id"] for row in dependencies],
                    proposed=[row["entity_id"] for row in ordered],
                    safe=True,
                    reason="dependency order is presentation metadata",
                )
        component_ids = (
            manifest.get("mathematical_definition", {})
            .get("semantic_profile", {})
            .get("component_ids", {})
        )
        if isinstance(component_ids, dict):
            for role, values in component_ids.items():
                if not isinstance(values, list) or not all(
                    isinstance(value, str) for value in values
                ):
                    continue
                ordered_values = sorted(set(values))
                if values != ordered_values:
                    propose(
                        entity_id=entity_id,
                        manifest=relative,
                        kind="semantic-component-order",
                        field=f"mathematical_definition.semantic_profile.component_ids.{role}",
                        current=values,
                        proposed=ordered_values,
                        safe=True,
                        reason="semantic component ids must be sorted and unique",
                    )
        recipe = manifest.get("proof_contract", {}).get("recipe", [])
        if not isinstance(recipe, list):
            recipe = []
        close_declaration = manifest.get("lean_contract", {}).get(
            "close_declaration"
        )
        for index, step in enumerate(recipe):
            if not isinstance(step, dict):
                continue
            outputs = step.get("output_component_ids")
            if not isinstance(outputs, list) or not all(
                isinstance(value, str) for value in outputs
            ):
                continue
            ordered_outputs = sorted(set(outputs))
            if outputs != ordered_outputs:
                propose(
                    entity_id=entity_id,
                    manifest=relative,
                    kind="recipe-output-order",
                    field=f"proof_contract.recipe[{index}].output_component_ids",
                    current=outputs,
                    proposed=ordered_outputs,
                    safe=True,
                    reason="recipe outputs must be sorted and unique",
                )
            for component_id in ordered_outputs:
                component = components.get(component_id)
                if not isinstance(component, dict):
                    propose(
                        entity_id=entity_id,
                        manifest=relative,
                        kind="missing-output-component",
                        field=f"proof_contract.recipe[{index}].output_component_ids",
                        current=component_id,
                        proposed=None,
                        safe=False,
                        reason="recipe output is absent from the semantic registry",
                    )
                    continue
                producer = component.get("producer_entity_id")
                # Recipe output_component_ids also describes transported
                # semantic claims; consuming another Gate's component is not
                # producer drift.  Rebind only an output already owned by this
                # exact producer.
                if (
                    producer == entity_id
                    and component.get("evidence_kind")
                    in GATE_OUTPUT_EVIDENCE_KINDS
                    and isinstance(close_declaration, str)
                    and close_declaration
                    and component.get("planned_declaration") != close_declaration
                ):
                    propose(
                        entity_id=entity_id,
                        manifest=relative,
                        kind="same-producer-planned-output-rebind",
                        field=f"component:{component_id}.planned_declaration",
                        current=component.get("planned_declaration"),
                        proposed=close_declaration,
                        safe=True,
                        reason="same producer recipe output must bind its close declaration",
                    )
    payload = {
        "schema_version": 1,
        "generated_at": utc_now(),
        "proposal_count": len(proposals),
        "safe_metadata_only_count": sum(
            row["safe_metadata_only"] is True for row in proposals
        ),
        "review_required_count": sum(
            row["safe_metadata_only"] is not True for row in proposals
        ),
        "proposals": proposals,
    }
    atomic_write_batch(
        {
            paths.generated_dir
            / "lean-metadata-plumbing-proposals.json": canonical_bytes(payload)
        }
    )
    return payload


def _payload_backed_missing_output_candidates(
    paths: ProjectPaths,
    payload: dict[str, Any],
    *,
    selected_entity_ids: set[str],
    selected_kinds: set[str],
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """Recover exact missing Gate outputs from already-reviewed payload files.

    A component registration is plumbing, not a new semantic decision, when an
    existing payload already fixes its definition, roles, reference, producer,
    and planned declaration and the live producer exposes that exact component
    in both its recipe and semantic profile.  Conflicting or incomplete payloads
    remain review work.  Claimed, correction-owned, and kernel-only closures are
    sealed so this batch operation cannot invalidate live work or receipts.
    """

    config = _load_config(paths)
    registry = load_json_stable(config.semantic_components_path)
    registry_rows = registry.get("components") if isinstance(registry, dict) else None
    if not isinstance(registry_rows, list):
        raise ValidationError("Lean semantic component registry is malformed")
    registered = {
        row.get("id"): row
        for row in registry_rows
        if isinstance(row, dict) and isinstance(row.get("id"), str)
    }
    references = load_json_stable(paths.references)
    known_references = {
        row.get("id")
        for row in references.get("references", [])
        if isinstance(row, dict) and isinstance(row.get("id"), str)
    } if isinstance(references, dict) else set()
    claims_payload = load_json_stable(config.entity_claims_path)
    status_payload = load_json_stable(config.entity_status_path)
    claims = claims_payload.get("claims", {}) if isinstance(claims_payload, dict) else {}
    statuses = status_payload.get("entities", {}) if isinstance(status_payload, dict) else {}
    protected_entities = set(claims) if isinstance(claims, dict) else set()
    protected_entities.update(
        str(row.get("entity_id", "")).strip()
        for row in list_lean_contract_errors(paths)
        if row.get("status") == "active"
    )
    if isinstance(statuses, dict):
        protected_entities.update(
            entity_id
            for entity_id, row in statuses.items()
            if isinstance(row, dict) and row.get("state") == "kernel-only"
        )

    manifest_cache: dict[str, tuple[Path, dict[str, Any]]] = {}
    component_consumers: dict[str, set[str]] = {}
    for manifest_path in sorted(config.gate_units_root.rglob(config.gate_manifest_name)):
        try:
            manifest = load_json_stable(manifest_path)
        except (ValidationError, OSError, json.JSONDecodeError):
            continue
        if not isinstance(manifest, dict):
            continue
        entity_id = str(manifest.get("entity_id", "")).strip()
        if not entity_id:
            continue
        manifest_cache[entity_id] = (manifest_path, manifest)
        profile = (
            manifest.get("mathematical_definition", {})
            .get("semantic_profile", {})
            .get("component_ids", {})
        )
        used: set[str] = set()
        if isinstance(profile, dict):
            for value in profile.values():
                if isinstance(value, str):
                    used.add(value)
                elif isinstance(value, list):
                    used.update(item for item in value if isinstance(item, str))
        recipe = manifest.get("proof_contract", {}).get("recipe", [])
        for step in recipe if isinstance(recipe, list) else []:
            if not isinstance(step, dict):
                continue
            outputs = step.get("output_component_ids", [])
            if isinstance(outputs, list):
                used.update(item for item in outputs if isinstance(item, str))
        for component_id in used:
            component_consumers.setdefault(component_id, set()).add(entity_id)

    wanted: dict[tuple[str, str], dict[str, Any]] = {}
    for proposal in payload.get("proposals", []):
        if not isinstance(proposal, dict) or proposal.get("kind") != "missing-output-component":
            continue
        entity_id = str(proposal.get("entity_id", "")).strip()
        component_id = str(proposal.get("current", "")).strip()
        if selected_entity_ids and entity_id not in selected_entity_ids:
            continue
        if selected_kinds and proposal["kind"] not in selected_kinds:
            continue
        if entity_id and component_id:
            wanted.setdefault((entity_id, component_id), proposal)

    payload_rows: dict[str, list[tuple[Path, dict[str, Any]]]] = {}

    def collect_rows(value: Any, source_path: Path) -> None:
        if isinstance(value, dict):
            component_id = value.get("id")
            if isinstance(component_id, str) and component_id:
                payload_rows.setdefault(component_id, []).append((source_path, value))
            for child in value.values():
                collect_rows(child, source_path)
        elif isinstance(value, list):
            for child in value:
                collect_rows(child, source_path)

    for payload_path in sorted(config.gate_units_root.rglob("*.json")):
        if payload_path.name in {config.gate_manifest_name, "kernel-receipt.json"}:
            continue
        try:
            collect_rows(load_json_stable(payload_path), payload_path)
        except (ValidationError, OSError, json.JSONDecodeError):
            continue

    accepted: list[dict[str, Any]] = []
    skipped: list[dict[str, Any]] = []
    accepted_ids: set[str] = set()
    for (entity_id, component_id), proposal in sorted(wanted.items()):
        if component_id in registered or component_id in accepted_ids:
            continue
        manifest_record = manifest_cache.get(entity_id)
        reason = None
        if manifest_record is None:
            reason = "producer manifest is absent or malformed"
        consumers = component_consumers.get(component_id, {entity_id})
        protected = sorted(consumers & protected_entities)
        if reason is None and protected:
            reason = "protected producer/consumer: " + ", ".join(protected)
        compatible: list[tuple[Path, dict[str, Any]]] = []
        inferred_roles: set[str] = set()
        producer_path = manifest_record[0] if manifest_record is not None else None
        producer_manifest = manifest_record[1] if manifest_record is not None else None
        if reason is None and isinstance(producer_manifest, dict):
            profile = (
                producer_manifest.get("mathematical_definition", {})
                .get("semantic_profile", {})
                .get("component_ids", {})
            )
            if isinstance(profile, dict):
                for role, value in profile.items():
                    values = [value] if isinstance(value, str) else value if isinstance(value, list) else []
                    if component_id in values and role in SEMANTIC_COMPONENT_ROLES:
                        inferred_roles.add(role)
            if not inferred_roles:
                reason = "producer semantic profile does not expose the output component"
        for source_path, row in payload_rows.get(component_id, []):
            if row.get("evidence_kind") not in GATE_OUTPUT_EVIDENCE_KINDS:
                continue
            if row.get("producer_entity_id") != entity_id:
                continue
            definition = row.get("definition")
            roles = row.get("roles")
            if not isinstance(definition, str) or len(definition.strip()) < 24:
                continue
            if (
                not isinstance(roles, list)
                or not roles
                or not all(role in SEMANTIC_COMPONENT_ROLES for role in roles)
                or not inferred_roles.issubset(set(roles))
            ):
                continue
            if not isinstance(row.get("planned_declaration"), str) or not row["planned_declaration"].strip():
                continue
            if row.get("reference_id") not in known_references:
                continue
            compatible.append((source_path, row))
        if reason is None and not compatible and isinstance(producer_manifest, dict):
            recipe = producer_manifest.get("proof_contract", {}).get("recipe", [])
            all_outputs = {
                output
                for step in recipe if isinstance(recipe, list)
                for output in (
                    step.get("output_component_ids", [])
                    if isinstance(step, dict)
                    and isinstance(step.get("output_component_ids", []), list)
                    else []
                )
                if isinstance(output, str)
            }
            statement = str(
                producer_manifest.get("mathematical_definition", {}).get(
                    "statement", ""
                )
            ).strip()
            reference_candidates = {
                str(producer_manifest.get("semantic_reference_id", "")).strip()
            }
            for step in recipe if isinstance(recipe, list) else []:
                if (
                    isinstance(step, dict)
                    and component_id in step.get("output_component_ids", [])
                ):
                    reference_candidates.add(str(step.get("reference_id", "")).strip())
            reference_candidates.discard("")
            close_declaration = str(
                producer_manifest.get("lean_contract", {}).get(
                    "close_declaration", ""
                )
            ).strip()
            if (
                all_outputs == {component_id}
                and len(statement) >= 24
                and len(reference_candidates) == 1
                and next(iter(reference_candidates)) in known_references
                and close_declaration
            ):
                compatible.append(
                    (
                        producer_path,
                        {
                            "id": component_id,
                            "evidence_kind": "gate-output-theorem",
                            "producer_entity_id": entity_id,
                            "planned_declaration": close_declaration,
                            "reference_id": next(iter(reference_candidates)),
                            "definition": statement,
                            "roles": sorted(inferred_roles),
                        },
                    )
                )
        if reason is None and not compatible:
            reason = "no complete producer-local semantic payload exists"
        if reason is not None:
            skipped.append({**proposal, "apply_blocker": reason})
            continue
        assert producer_path is not None
        local = [item for item in compatible if item[0].parent == producer_path.parent]
        candidates = local or compatible

        def identity(row: dict[str, Any]) -> bytes:
            return canonical_bytes(
                {
                    "id": component_id,
                    "evidence_kind": row.get("evidence_kind"),
                    "producer_entity_id": entity_id,
                    "planned_declaration": row.get("planned_declaration"),
                    "reference_id": row.get("reference_id"),
                    "definition": row.get("definition"),
                    "roles": sorted(set(row.get("roles", [])) | inferred_roles),
                }
            )

        identities = {identity(row) for _, row in candidates}
        if len(identities) != 1:
            skipped.append(
                {**proposal, "apply_blocker": "conflicting complete semantic payloads"}
            )
            continue
        selected = json.loads(next(iter(identities)).decode("utf-8"))
        aliases = sorted(
            str(row.get("id"))
            for row in registry_rows
            if isinstance(row, dict) and _semantic_component_exact_alias(row, selected)
        )
        if aliases:
            skipped.append(
                {
                    **proposal,
                    "apply_blocker": (
                        "exact semantic alias already exists; manifest must reuse "
                        + aliases[0]
                    ),
                }
            )
            continue
        accepted.append(selected)
        accepted_ids.add(component_id)
    return accepted, skipped


LEAN_METADATA_PRESENTATION_KINDS = frozenset(
    {
        "dependency-order",
        "semantic-component-order",
        "recipe-output-order",
    }
)


def _migrate_lean_atomicity_attestation(manifest: dict[str, Any]) -> bool:
    """Carry a valid legacy review onto the current canonical protocol."""

    value = manifest.get("adversarial_atomicity_attestation")
    if value is None:
        return True
    try:
        if validate_atomicity_attestation(manifest) is not None:
            value["contract_sha256"] = atomicity_attestation_contract_sha256(manifest)
            return True
    except ValidationError:
        pass
    if not isinstance(value, dict) or not isinstance(value.get("review"), dict):
        return False
    review = value["review"]
    try:
        migrated = build_atomicity_attestation(
            manifest,
            reviewer=str(value.get("reviewer") or ""),
            reviewed_at_utc=str(value.get("reviewed_at_utc") or ""),
            fresh_agent_simulation=str(review.get("fresh_agent_simulation") or ""),
            failure_probe=str(review.get("failure_probe") or ""),
            black_box_audit=str(review.get("black_box_audit") or ""),
        )
    except ValidationError:
        return False
    manifest["adversarial_atomicity_attestation"] = migrated
    return True


def _apply_lean_metadata_presentation_proposal(
    manifest: dict[str, Any], proposal: dict[str, Any]
) -> None:
    """Apply one audited set-valued/presentation-only manifest rewrite."""

    kind = proposal.get("kind")
    proposed = proposal.get("proposed")
    if kind == "dependency-order":
        dependencies = manifest.get("dependencies")
        if not isinstance(dependencies, list):
            raise ValidationError("metadata proposal dependencies are no longer a list")
        manifest["dependencies"] = sorted(
            dependencies,
            key=lambda row: row.get("entity_id", "") if isinstance(row, dict) else "",
        )
        return
    if kind == "semantic-component-order":
        field = proposal.get("field")
        if not isinstance(field, str) or "." not in field:
            raise ValidationError("semantic component proposal field is malformed")
        role = field.rsplit(".", 1)[-1]
        component_ids = (
            manifest.get("mathematical_definition", {})
            .get("semantic_profile", {})
            .get("component_ids")
        )
        if not isinstance(component_ids, dict) or not isinstance(proposed, list):
            raise ValidationError("semantic component proposal is no longer applicable")
        component_ids[role] = list(proposed)
        return
    if kind == "recipe-output-order":
        field = proposal.get("field")
        match = re.fullmatch(
            r"proof_contract\.recipe\[(\d+)\]\.output_component_ids",
            str(field or ""),
        )
        recipe = manifest.get("proof_contract", {}).get("recipe")
        if match is None or not isinstance(recipe, list) or not isinstance(proposed, list):
            raise ValidationError("recipe output proposal is no longer applicable")
        index = int(match.group(1))
        if index >= len(recipe) or not isinstance(recipe[index], dict):
            raise ValidationError("recipe output proposal index is no longer applicable")
        recipe[index]["output_component_ids"] = list(proposed)
        return
    raise ValidationError(f"metadata proposal kind is not auto-applicable: {kind}")


def _lean_metadata_plumbing_apply_candidates(
    paths: ProjectPaths,
    payload: dict[str, Any],
    *,
    selected_entity_ids: set[str],
    selected_kinds: set[str],
) -> tuple[dict[str, list[dict[str, Any]]], list[dict[str, Any]]]:
    """Return safe pre-claim rewrites and explicit fail-closed deferrals."""

    config = _load_config(paths)
    claims_payload = load_json_stable(config.entity_claims_path)
    status_payload = load_json_stable(config.entity_status_path)
    claims = claims_payload.get("claims", {}) if isinstance(claims_payload, dict) else {}
    statuses = (
        status_payload.get("entities", {}) if isinstance(status_payload, dict) else {}
    )
    active_error_entities = {
        str(row.get("entity_id", "")).strip()
        for row in list_lean_contract_errors(paths)
        if row.get("status") == "active"
    }
    grouped: dict[str, list[dict[str, Any]]] = {}
    skipped: list[dict[str, Any]] = []
    for proposal in payload.get("proposals", []):
        if not isinstance(proposal, dict) or proposal.get("safe_metadata_only") is not True:
            continue
        entity_id = str(proposal.get("entity_id") or "").strip()
        kind = str(proposal.get("kind") or "").strip()
        if selected_entity_ids and entity_id not in selected_entity_ids:
            continue
        if selected_kinds and kind not in selected_kinds:
            continue
        reason = None
        if kind not in LEAN_METADATA_PRESENTATION_KINDS:
            continue
        if isinstance(claims, dict) and entity_id in claims:
            reason = "entity is actively claimed"
        elif (
            isinstance(statuses, dict)
            and isinstance(statuses.get(entity_id), dict)
            and statuses[entity_id].get("state") == "kernel-only"
        ):
            reason = "entity is already kernel-only"
        elif entity_id in active_error_entities:
            reason = "entity has an active correction contract"
        manifest_relative = proposal.get("manifest")
        manifest = None
        if reason is None:
            if not isinstance(manifest_relative, str) or not manifest_relative:
                reason = "manifest path is missing"
            else:
                try:
                    manifest = load_json_stable(
                        resolve_inside(paths.root, manifest_relative, must_exist=True)
                    )
                except (ValidationError, OSError, json.JSONDecodeError) as exc:
                    reason = str(exc)
        if reason is None and isinstance(manifest, dict):
            if manifest.get("adversarial_atomicity_attestation") is not None:
                probe = json.loads(json.dumps(manifest))
                if not _migrate_lean_atomicity_attestation(probe):
                    reason = "current adversarial attestation is stale or invalid"
        if reason is not None:
            skipped.append({**proposal, "apply_blocker": reason})
            continue
        grouped.setdefault(entity_id, []).append(proposal)
    return grouped, skipped


def _apply_lean_metadata_output_rebinds_unlocked(
    paths: ProjectPaths,
    payload: dict[str, Any],
    *,
    selected_entity_ids: set[str],
    selected_kinds: set[str],
) -> tuple[list[dict[str, Any]], list[dict[str, Any]], dict[Path, bytes]]:
    """Rebind safe same-producer outputs and their frozen component pins."""

    config = _load_config(paths)
    registry = load_json_stable(config.semantic_components_path)
    lock = load_json_stable(config.plan_lock_path)
    claims_payload = load_json_stable(config.entity_claims_path)
    status_payload = load_json_stable(config.entity_status_path)
    rows = registry.get("components") if isinstance(registry, dict) else None
    contracts = lock.get("entity_contracts") if isinstance(lock, dict) else None
    if not isinstance(rows, list) or not isinstance(contracts, dict):
        raise ValidationError("component registry or frozen plan is malformed")
    component_index = {
        row.get("id"): row
        for row in rows
        if isinstance(row, dict) and isinstance(row.get("id"), str)
    }
    claims = claims_payload.get("claims", {}) if isinstance(claims_payload, dict) else {}
    statuses = status_payload.get("entities", {}) if isinstance(status_payload, dict) else {}
    active_error_entities = {
        str(row.get("entity_id", "")).strip()
        for row in list_lean_contract_errors(paths)
        if row.get("status") == "active"
    }
    protected_entities = set(claims) if isinstance(claims, dict) else set()
    protected_entities.update(active_error_entities)
    if isinstance(statuses, dict):
        protected_entities.update(
            entity_id
            for entity_id, row in statuses.items()
            if isinstance(row, dict) and row.get("state") == "kernel-only"
        )
    applied: list[dict[str, Any]] = []
    skipped: list[dict[str, Any]] = []
    changed_component_ids: set[str] = set()
    for proposal in payload.get("proposals", []):
        if (
            not isinstance(proposal, dict)
            or proposal.get("safe_metadata_only") is not True
            or proposal.get("kind") != "same-producer-planned-output-rebind"
        ):
            continue
        entity_id = str(proposal.get("entity_id") or "").strip()
        if selected_entity_ids and entity_id not in selected_entity_ids:
            continue
        if selected_kinds and proposal["kind"] not in selected_kinds:
            continue
        field = str(proposal.get("field") or "")
        match = re.fullmatch(r"component:([^\.]+)\.planned_declaration", field)
        component_id = match.group(1) if match is not None else ""
        component = component_index.get(component_id)
        reason = None
        if not isinstance(component, dict):
            reason = "semantic component is absent from the registry"
        elif component.get("producer_entity_id") != entity_id:
            reason = "semantic component producer changed"
        elif component.get("evidence_kind") not in GATE_OUTPUT_EVIDENCE_KINDS:
            reason = "semantic component is not a Gate output"
        elif component.get("planned_declaration") != proposal.get("current"):
            if component.get("planned_declaration") == proposal.get("proposed"):
                continue
            reason = "semantic component changed after proposal generation"
        manifest = None
        if reason is None:
            try:
                manifest = load_json_stable(
                    resolve_inside(paths.root, proposal["manifest"], must_exist=True)
                )
            except (ValidationError, OSError, json.JSONDecodeError) as exc:
                reason = str(exc)
        close_declaration = (
            manifest.get("lean_contract", {}).get("close_declaration")
            if isinstance(manifest, dict)
            else None
        )
        if reason is None and proposal.get("proposed") != close_declaration:
            reason = "proposal no longer matches the producer close declaration"
        consumers = {
            consumer_id
            for consumer_id, contract in contracts.items()
            if isinstance(contract, dict)
            and component_id in contract.get("semantic_component_closure_ids", [])
        }
        blocked_consumers = sorted((consumers | {entity_id}) & protected_entities)
        if reason is None and blocked_consumers:
            reason = "protected producer/consumer: " + ", ".join(blocked_consumers)
        if reason is not None:
            skipped.append({**proposal, "apply_blocker": reason})
            continue
        before = component.get("planned_declaration")
        component["planned_declaration"] = proposal["proposed"]
        changed_component_ids.add(component_id)
        applied.append(
            {
                "entity_id": entity_id,
                "component_id": component_id,
                "before": before,
                "after": proposal["proposed"],
                "consumer_entity_ids": sorted(consumers),
            }
        )
    if not applied:
        return applied, skipped, {}
    registry_bytes = canonical_bytes(registry)
    next_lock = json.loads(json.dumps(lock))
    component_hashes = next_lock.setdefault("semantic_component_sha256s", {})
    for component_id in changed_component_ids:
        component_hashes[component_id] = sha256_bytes(
            canonical_bytes(component_index[component_id])
        )
    next_lock["semantic_components_sha256"] = sha256_bytes(registry_bytes)
    next_lock["proof_engine_version"] = __version__
    next_lock["frozen_at"] = utc_now()
    next_lock["plan_sha256"] = sha256_bytes(
        canonical_bytes(
            {
                "root_entities": next_lock.get("root_entities", []),
                "compatibility_entity_contracts": next_lock.get(
                    "entity_contracts", {}
                ),
            }
        )
    )
    return applied, skipped, {
        config.semantic_components_path: registry_bytes,
        config.plan_lock_path: canonical_bytes(next_lock),
    }


def _apply_lean_metadata_plumbing(
    paths: ProjectPaths,
    *,
    selected_entity_ids: set[str],
    selected_kinds: set[str],
) -> dict[str, Any]:
    """Normalize old presentation metadata in one audited project transaction."""

    config = _load_config(paths)
    with registry_lock(paths.lock):
        payload = _lean_metadata_plumbing_proposals(paths)
        payload_components, payload_component_skipped = (
            _payload_backed_missing_output_candidates(
                paths,
                payload,
                selected_entity_ids=selected_entity_ids,
                selected_kinds=selected_kinds,
            )
        )
        payload_component_registrations: list[dict[str, Any]] = []
        if payload_components:
            registry = load_json_stable(config.semantic_components_path)
            rows = registry.get("components") if isinstance(registry, dict) else None
            if not isinstance(rows, list):
                raise ValidationError("Lean semantic component registry is malformed")
            known_ids = {
                row.get("id")
                for row in rows
                if isinstance(row, dict) and isinstance(row.get("id"), str)
            }
            for component in payload_components:
                component_id = component["id"]
                if component_id in known_ids:
                    continue
                rows.append(component)
                known_ids.add(component_id)
                payload_component_registrations.append(
                    {
                        "component_id": component_id,
                        "producer_entity_id": component["producer_entity_id"],
                        "planned_declaration": component["planned_declaration"],
                    }
                )
            if payload_component_registrations:
                rows.sort(key=lambda row: str(row.get("id", "")))
                registry_bytes = canonical_bytes(registry)
                plan = load_json_stable(config.plan_lock_path)
                if not isinstance(plan, dict):
                    raise ValidationError("frozen Lean plan is malformed")
                hashes = plan.setdefault("semantic_component_sha256s", {})
                if not isinstance(hashes, dict):
                    raise ValidationError("frozen semantic component hashes are malformed")
                component_index = {
                    row["id"]: row
                    for row in rows
                    if isinstance(row, dict) and isinstance(row.get("id"), str)
                }
                for registration in payload_component_registrations:
                    component_id = registration["component_id"]
                    hashes[component_id] = sha256_bytes(
                        canonical_bytes(component_index[component_id])
                    )
                plan["semantic_components_sha256"] = sha256_bytes(registry_bytes)
                plan["proof_engine_version"] = __version__
                plan["frozen_at"] = utc_now()
                plan["plan_sha256"] = sha256_bytes(
                    canonical_bytes(
                        {
                            "root_entities": plan.get("root_entities", []),
                            "compatibility_entity_contracts": plan.get(
                                "entity_contracts", {}
                            ),
                        }
                    )
                )
                atomic_write_batch(
                    {
                        config.semantic_components_path: registry_bytes,
                        config.plan_lock_path: canonical_bytes(plan),
                    }
                )
                # The registry changed the live proposal set; do not carry stale
                # missing-component diagnostics into the rest of the transaction.
                payload = _lean_metadata_plumbing_proposals(paths)
        grouped, skipped = _lean_metadata_plumbing_apply_candidates(
            paths,
            payload,
            selected_entity_ids=selected_entity_ids,
            selected_kinds=selected_kinds,
        )
        skipped.extend(payload_component_skipped)
        component_rebinds, component_skipped, component_writes = (
            _apply_lean_metadata_output_rebinds_unlocked(
                paths,
                payload,
                selected_entity_ids=selected_entity_ids,
                selected_kinds=selected_kinds,
            )
        )
        skipped.extend(component_skipped)
        writes: dict[Path, bytes] = {}
        writes.update(component_writes)
        changes: list[dict[str, Any]] = []
        plan_payload = load_json_stable(config.plan_lock_path)
        frozen_contracts = (
            plan_payload.get("entity_contracts", {})
            if isinstance(plan_payload, dict)
            else {}
        )
        for entity_id, proposals in sorted(grouped.items()):
            manifest_relative = proposals[0]["manifest"]
            manifest_path = resolve_inside(
                paths.root, manifest_relative, must_exist=True
            )
            manifest = load_json_stable(manifest_path)
            if not isinstance(manifest, dict) or manifest.get("entity_id") != entity_id:
                skipped.extend(
                    {**proposal, "apply_blocker": "manifest identity changed"}
                    for proposal in proposals
                )
                continue
            before_sha256 = sha256_file(manifest_path)
            frozen_contract = (
                frozen_contracts.get(entity_id)
                if isinstance(frozen_contracts, dict)
                else None
            )
            presentation_only_without_profile = False
            try:
                before_fingerprint = _manifest_semantic_fingerprint(manifest)
            except ValidationError as exc:
                # Old, not-yet-adopted manifests often predate semantic_profile.
                # Sorting set-valued containers before adoption changes no
                # mathematical data and cannot invalidate a frozen contract.
                # For a frozen legacy manifest require the exact prior pin.
                exact_frozen_pin = (
                    isinstance(frozen_contract, dict)
                    and frozen_contract.get("manifest_sha256") == before_sha256
                )
                if frozen_contract is None or exact_frozen_pin:
                    before_fingerprint = None
                    presentation_only_without_profile = True
                else:
                    skipped.extend(
                        {**proposal, "apply_blocker": str(exc)}
                        for proposal in proposals
                    )
                    continue
            candidate = json.loads(json.dumps(manifest))
            for proposal in proposals:
                _apply_lean_metadata_presentation_proposal(candidate, proposal)
            if candidate.get("adversarial_atomicity_attestation") is not None:
                if not _migrate_lean_atomicity_attestation(candidate):
                    skipped.extend(
                        {
                            **proposal,
                            "apply_blocker": "attestation metadata migration failed validation",
                        }
                        for proposal in proposals
                    )
                    continue
            after_fingerprint = (
                None
                if presentation_only_without_profile
                else _manifest_semantic_fingerprint(candidate)
            )
            if (
                not presentation_only_without_profile
                and after_fingerprint != before_fingerprint
            ):
                skipped.extend(
                    {
                        **proposal,
                        "apply_blocker": (
                            "normalization changed the mathematical semantic fingerprint"
                        ),
                    }
                    for proposal in proposals
                )
                continue
            candidate_bytes = canonical_bytes(candidate)
            after_sha256 = sha256_bytes(candidate_bytes)
            if before_sha256 == after_sha256:
                continue
            writes[manifest_path] = candidate_bytes
            changes.append(
                {
                    "entity_id": entity_id,
                    "manifest": manifest_relative,
                    "before_sha256": before_sha256,
                    "after_sha256": after_sha256,
                    "semantic_fingerprint": before_fingerprint,
                    "presentation_only_without_semantic_profile": (
                        presentation_only_without_profile
                    ),
                    "frozen_contract_present": (
                        isinstance(frozen_contracts, dict)
                        and entity_id in frozen_contracts
                    ),
                    "proposal_kinds": sorted(
                        {str(proposal["kind"]) for proposal in proposals}
                    ),
                    "proposal_count": len(proposals),
                    "proposals": [
                        {
                            "kind": proposal.get("kind"),
                            "field": proposal.get("field"),
                            "current": proposal.get("current"),
                            "proposed": proposal.get("proposed"),
                        }
                        for proposal in proposals
                    ],
                }
            )
        audit_path = paths.generated_dir / "lean-metadata-plumbing-apply.json"
        audit = {
            "schema_version": 1,
            "generated_at": utc_now(),
            "applied": True,
            "changed_entity_count": len(changes),
            "changed_proposal_count": (
                sum(row["proposal_count"] for row in changes)
                + len(component_rebinds)
                + len(payload_component_registrations)
            ),
            "component_rebind_count": len(component_rebinds),
            "component_rebinds": component_rebinds,
            "payload_component_registration_count": len(
                payload_component_registrations
            ),
            "payload_component_registrations": payload_component_registrations,
            "skipped_count": len(skipped),
            "changes": changes,
            "skipped": skipped,
        }
        writes[audit_path] = canonical_bytes(audit)
        atomic_write_batch(writes)

    changed_entity_ids = [row["entity_id"] for row in changes]
    plan_blockers = _reconcile_lean_metadata_presentation_contracts(
        paths, changes
    )
    audit["plan_reconcile_blockers"] = plan_blockers
    audit["plan_reconciled_entity_count"] = len(changed_entity_ids) - len(plan_blockers)
    atomic_write_batch({audit_path: canonical_bytes(audit)})
    return audit


def _reconcile_lean_metadata_presentation_contracts(
    paths: ProjectPaths, changes: list[dict[str, Any]]
) -> dict[str, str]:
    """Refresh only frozen manifest pins proven target-equivalent above.

    The general claim migration intentionally validates component closure.  A
    presentation-only rewrite must not be blocked by an unrelated missing
    component elsewhere in the selected Gate's open proof subtree.  This
    transaction therefore updates only manifest hashes after rechecking the
    frozen mathematical fingerprint and exact Gate/close/dependency contract.
    """

    config = _load_config(paths)
    blockers: dict[str, str] = {}
    proposals_path = paths.generated_dir / "lean-metadata-plumbing-proposals.json"
    proposals_payload = load_json_stable(proposals_path)
    proposal_index: dict[str, list[dict[str, Any]]] = {}
    for change in changes:
        entity_id = change.get("entity_id")
        embedded = change.get("proposals")
        if isinstance(entity_id, str) and isinstance(embedded, list):
            proposal_index[entity_id] = [
                row
                for row in embedded
                if isinstance(row, dict)
                and row.get("kind") in LEAN_METADATA_PRESENTATION_KINDS
            ]
    embedded_proposal_entity_ids = set(proposal_index)
    if isinstance(proposals_payload, dict):
        for proposal in proposals_payload.get("proposals", []):
            if (
                isinstance(proposal, dict)
                and proposal.get("kind") in LEAN_METADATA_PRESENTATION_KINDS
                and isinstance(proposal.get("entity_id"), str)
                and proposal["entity_id"] not in embedded_proposal_entity_ids
            ):
                proposal_index.setdefault(proposal["entity_id"], []).append(proposal)

    def legacy_semantic_fingerprint(manifest: dict[str, Any]) -> str:
        definition = manifest.get("mathematical_definition")
        profile = (
            definition.get("semantic_profile") if isinstance(definition, dict) else None
        )
        if not isinstance(definition, dict) or not isinstance(profile, dict):
            raise ValidationError("gate manifest lacks semantic_profile")
        return sha256_bytes(
            canonical_bytes(
                {
                    "statement": str(definition.get("statement", "")).strip(),
                    "variables": str(definition.get("variables", "")).strip(),
                    "object": str(profile.get("object", "")).strip(),
                    "scope": str(profile.get("scope", "")).strip(),
                    "normalization": str(profile.get("normalization", "")).strip(),
                    "component_ids": profile.get("component_ids"),
                }
            )
        )

    def reconstruct_prior_manifest(
        entity_id: str, manifest: dict[str, Any]
    ) -> dict[str, Any]:
        prior = json.loads(json.dumps(manifest))
        for proposal in proposal_index.get(entity_id, []):
            kind = proposal.get("kind")
            current = proposal.get("current")
            if kind == "dependency-order":
                dependencies = prior.get("dependencies")
                if not isinstance(dependencies, list) or not isinstance(current, list):
                    raise ValidationError("cannot reconstruct prior dependency order")
                rows = {
                    item.get("entity_id"): item
                    for item in dependencies
                    if isinstance(item, dict)
                    and isinstance(item.get("entity_id"), str)
                }
                if set(rows) != set(current) or len(rows) != len(dependencies):
                    raise ValidationError("prior dependency order is not reversible")
                prior["dependencies"] = [rows[entity] for entity in current]
            elif kind == "semantic-component-order":
                field = proposal.get("field")
                role = str(field or "").rsplit(".", 1)[-1]
                component_ids = (
                    prior.get("mathematical_definition", {})
                    .get("semantic_profile", {})
                    .get("component_ids")
                )
                if not isinstance(component_ids, dict) or not isinstance(current, list):
                    raise ValidationError("cannot reconstruct prior component order")
                component_ids[role] = list(current)
            elif kind == "recipe-output-order":
                field = proposal.get("field")
                match = re.fullmatch(
                    r"proof_contract\.recipe\[(\d+)\]\.output_component_ids",
                    str(field or ""),
                )
                recipe = prior.get("proof_contract", {}).get("recipe")
                if (
                    match is None
                    or not isinstance(recipe, list)
                    or not isinstance(current, list)
                ):
                    raise ValidationError("cannot reconstruct prior recipe output order")
                recipe[int(match.group(1))]["output_component_ids"] = list(current)
        return prior

    with registry_lock(paths.lock):
        lock = load_json_stable(config.plan_lock_path)
        contracts = lock.get("entity_contracts") if isinstance(lock, dict) else None
        manifests = lock.get("manifests") if isinstance(lock, dict) else None
        if not isinstance(contracts, dict) or not isinstance(manifests, dict):
            return {"__transaction__": "frozen Lean plan lacks entity contracts"}
        next_lock = json.loads(json.dumps(lock))
        next_contracts = next_lock["entity_contracts"]
        next_manifests = next_lock["manifests"]
        changed = False
        for row in changes:
            entity_id = str(row.get("entity_id") or "").strip()
            manifest_relative = row.get("manifest")
            contract = contracts.get(entity_id)
            if not isinstance(contract, dict):
                if row.get("frozen_contract_present") is False:
                    continue
                blockers[entity_id] = "entity is absent from the frozen plan"
                continue
            if not isinstance(manifest_relative, str) or contract.get(
                "manifest"
            ) != manifest_relative:
                blockers[entity_id] = "frozen/live manifest path differs"
                continue
            try:
                manifest_path = resolve_inside(
                    paths.root, manifest_relative, must_exist=True
                )
                manifest = load_json_stable(manifest_path)
                if not isinstance(manifest, dict):
                    raise ValidationError("manifest is not an object")
                live_sha256 = sha256_file(manifest_path)
                if row.get("after_sha256") != live_sha256:
                    raise ValidationError("manifest changed after metadata normalization")
                migrated_fingerprint = False
                presentation_only_without_profile = bool(
                    row.get("presentation_only_without_semantic_profile")
                )
                live_fingerprint = (
                    None
                    if presentation_only_without_profile
                    else _manifest_semantic_fingerprint(manifest)
                )
                if (
                    not presentation_only_without_profile
                    and live_fingerprint != contract.get("semantic_fingerprint")
                ):
                    prior_manifest = reconstruct_prior_manifest(entity_id, manifest)
                    reconstructed_prior_sha256 = sha256_bytes(
                        canonical_bytes(prior_manifest)
                    )
                    exact_prior_pin = row.get("before_sha256") == contract.get(
                        "manifest_sha256"
                    )
                    if not exact_prior_pin:
                        if reconstructed_prior_sha256 != row.get("before_sha256"):
                            raise ValidationError(
                                "cannot prove the normalized manifest's exact prior SHA"
                            )
                        if legacy_semantic_fingerprint(prior_manifest) != contract.get(
                            "semantic_fingerprint"
                        ):
                            raise ValidationError(
                                "prior manifest does not match the frozen semantic fingerprint"
                            )
                    migrated_fingerprint = True
                lean_contract = manifest.get("lean_contract")
                if not isinstance(lean_contract, dict):
                    raise ValidationError("manifest lacks lean_contract")
                if manifest.get("gate_kind") != contract.get("gate_kind"):
                    raise ValidationError("gate kind changed")
                if lean_contract.get("gate_declaration") != contract.get(
                    "gate_declaration"
                ) or lean_contract.get("close_declaration") != contract.get(
                    "close_declaration"
                ):
                    raise ValidationError("Gate or close declaration changed")
                dependencies = manifest.get("dependencies")
                if not isinstance(dependencies, list) or not all(
                    isinstance(item, dict)
                    and isinstance(item.get("entity_id"), str)
                    for item in dependencies
                ):
                    raise ValidationError("manifest dependencies are malformed")
                live_dependencies = sorted(item["entity_id"] for item in dependencies)
                if live_dependencies != sorted(contract.get("depends_on", [])):
                    raise ValidationError("dependency set changed")
            except (ValidationError, OSError, json.JSONDecodeError) as exc:
                blockers[entity_id] = str(exc)
                continue
            next_contracts[entity_id]["manifest_sha256"] = live_sha256
            next_contracts[entity_id]["manifest_contract_sha256"] = (
                _manifest_contract_sha256(manifest)
            )
            if migrated_fingerprint and live_fingerprint is not None:
                next_contracts[entity_id]["semantic_fingerprint"] = live_fingerprint
            next_manifests[manifest_relative] = live_sha256
            changed = True
        if changed:
            next_lock["proof_engine_version"] = __version__
            next_lock["frozen_at"] = utc_now()
            next_lock["plan_sha256"] = sha256_bytes(
                canonical_bytes(
                    {
                        "root_entities": next_lock.get("root_entities", []),
                        "compatibility_entity_contracts": next_contracts,
                    }
                )
            )
            atomic_write_batch({config.plan_lock_path: canonical_bytes(next_lock)})
    return dict(sorted(blockers.items()))


def _resume_lean_metadata_plumbing_audit(paths: ProjectPaths) -> dict[str, Any]:
    audit_path = paths.generated_dir / "lean-metadata-plumbing-apply.json"
    audit = load_json_stable(audit_path)
    if not isinstance(audit, dict) or not isinstance(audit.get("changes"), list):
        raise ValidationError("metadata plumbing apply audit is malformed")
    changes = [row for row in audit["changes"] if isinstance(row, dict)]
    blockers = _reconcile_lean_metadata_presentation_contracts(paths, changes)
    audit["resumed_at"] = utc_now()
    audit["plan_reconcile_blockers"] = blockers
    audit["plan_reconciled_entity_count"] = len(changes) - len(blockers)
    atomic_write_batch({audit_path: canonical_bytes(audit)})
    return audit


def _cmd_lean_contract_propose_metadata_plumbing(
    args: argparse.Namespace,
) -> int:
    paths = _project(args)
    selected_entity_ids = set(args.entity or [])
    selected_kinds = set(args.kind or [])
    if args.resume_audit:
        payload = _resume_lean_metadata_plumbing_audit(paths)
    elif args.apply:
        payload = _apply_lean_metadata_plumbing(
            paths,
            selected_entity_ids=selected_entity_ids,
            selected_kinds=selected_kinds,
        )
    else:
        payload = _lean_metadata_plumbing_proposals(paths)
        if selected_entity_ids or selected_kinds:
            filtered = [
                row
                for row in payload["proposals"]
                if (not selected_entity_ids or row.get("entity_id") in selected_entity_ids)
                and (not selected_kinds or row.get("kind") in selected_kinds)
            ]
            payload = {
                **payload,
                "proposal_count": len(filtered),
                "safe_metadata_only_count": sum(
                    row.get("safe_metadata_only") is True for row in filtered
                ),
                "review_required_count": sum(
                    row.get("safe_metadata_only") is not True for row in filtered
                ),
                "proposals": filtered,
            }
    if args.json:
        print(json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False))
    elif args.apply or args.resume_audit:
        print(
            "METADATA-PLUMBING-APPLIED "
            f"entities={payload['changed_entity_count']} "
            f"proposals={payload['changed_proposal_count']} "
            f"skipped={payload['skipped_count']} "
            f"plan-blockers={len(payload['plan_reconcile_blockers'])} "
            "audit=.proof-engine/generated/lean-metadata-plumbing-apply.json"
        )
    else:
        print(
            "METADATA-PLUMBING-PROPOSALS "
            f"total={payload['proposal_count']} "
            f"safe={payload['safe_metadata_only_count']} "
            f"review-required={payload['review_required_count']} "
            "output=.proof-engine/generated/lean-metadata-plumbing-proposals.json"
        )
    return (
        2
        if (args.apply or args.resume_audit) and payload["plan_reconcile_blockers"]
        else 0
    )


LEAN_NEXT_RESERVATION_SCHEMA_VERSION = 1
LEAN_NEXT_RESERVATION_SECONDS = 60
LEAN_CLAIM_PROVISIONAL_SECONDS = 900


def _lean_next_reservations_path(paths: ProjectPaths) -> Path:
    return paths.engine_dir / "cache" / "lean-next-reservations.json"


def _lean_next_reservations_lock_path(paths: ProjectPaths) -> Path:
    # Scheduler reservations are intentionally independent of the semantic
    # registry lock.  `next` must stay fast while attest/refreeze/claim
    # transactions serialize larger project metadata updates.
    return paths.engine_dir / "cache" / "lean-next-reservations.lock.json"


def _parse_lean_next_reservation_time(value: Any, *, field: str) -> datetime:
    if not isinstance(value, str) or not value.strip():
        raise ValidationError(f"Lean next reservation {field} must be an ISO timestamp")
    try:
        parsed = datetime.fromisoformat(value)
    except ValueError as exc:
        raise ValidationError(
            f"Lean next reservation {field} is not an ISO timestamp: {value}"
        ) from exc
    if parsed.tzinfo is None:
        raise ValidationError(f"Lean next reservation {field} must include a timezone")
    return parsed.astimezone(timezone.utc)


def _load_lean_next_reservations(paths: ProjectPaths) -> dict[str, Any]:
    reservation_path = _lean_next_reservations_path(paths)
    if not reservation_path.is_file():
        return {
            "schema_version": LEAN_NEXT_RESERVATION_SCHEMA_VERSION,
            "reservations": {},
        }
    payload = load_json(reservation_path)
    if not isinstance(payload, dict):
        raise ValidationError("Lean next reservation registry must be a JSON object")
    if payload.get("schema_version") != LEAN_NEXT_RESERVATION_SCHEMA_VERSION:
        raise ValidationError(
            "Lean next reservation registry schema is unsupported; remove only after "
            "confirming no scheduler process is active"
        )
    reservations = payload.get("reservations")
    if not isinstance(reservations, dict):
        raise ValidationError("Lean next reservation registry reservations must be an object")
    for entity_id, row in reservations.items():
        if not isinstance(entity_id, str) or not entity_id:
            raise ValidationError("Lean next reservation entity ids must be nonempty strings")
        if not isinstance(row, dict) or row.get("entity_id") != entity_id:
            raise ValidationError(
                f"Lean next reservation row is malformed for entity {entity_id}"
            )
        _parse_lean_next_reservation_time(row.get("reserved_at"), field="reserved_at")
        _parse_lean_next_reservation_time(row.get("expires_at"), field="expires_at")
    return payload


def _active_lean_next_reservations(
    payload: dict[str, Any], *, now: datetime
) -> dict[str, dict[str, Any]]:
    active: dict[str, dict[str, Any]] = {}
    for entity_id, row in payload.get("reservations", {}).items():
        expires_at = _parse_lean_next_reservation_time(
            row.get("expires_at"), field="expires_at"
        )
        if expires_at > now:
            active[entity_id] = row
    return dict(sorted(active.items()))


def _drop_requester_soft_lean_next_reservations(
    reservations: dict[str, dict[str, Any]], *, requester_id: str | None
) -> dict[str, dict[str, Any]]:
    """Let one requester refresh its own unclaimed scheduler tickets.

    A ticket carrying ``claim_agent_id`` is a provisional claim admission and
    remains exclusive.  Ordinary soft tickets are replaceable by the same
    requester, while every other requester's ticket remains protected.
    """

    if not requester_id:
        return dict(sorted(reservations.items()))
    return dict(
        sorted(
            (
                entity_id,
                row,
            )
            for entity_id, row in reservations.items()
            if not (
                row.get("requester_id") == requester_id
                and not row.get("claim_agent_id")
            )
        )
    )


def _active_authoritative_lean_claim_entity_ids(
    config: Any, *, now: datetime
) -> set[str]:
    """Read the atomic claim registry after a possibly slow frontier scan.

    The scheduler must not trust the ownership bits captured at the beginning
    of ``lean_work_frontier``: another worker may publish a claim while that
    read-only scan is still running.  A stable double read gives ``next`` a
    final live-owner filter without waiting behind the global writer lock.
    """

    if not config.entity_claims_path.is_file():
        return set()
    payload = load_json_stable(config.entity_claims_path)
    if not isinstance(payload, dict) or payload.get("schema_version") != 1:
        raise ValidationError("lean-entity-claims.json schema_version must be 1")
    claims = payload.get("claims")
    if not isinstance(claims, dict):
        raise ValidationError("lean-entity-claims.json.claims must be an object")
    active: set[str] = set()
    for key, row in claims.items():
        if not isinstance(key, str) or not isinstance(row, dict):
            raise ValidationError("Lean entity claim entry is malformed")
        entity_id = row.get("entity_id")
        if not isinstance(entity_id, str) or not entity_id:
            raise ValidationError(f"Lean entity claim {key} lacks entity_id")
        expires_at = _parse_lean_next_reservation_time(
            row.get("expires_at"), field=f"claim {key}.expires_at"
        )
        if expires_at > now:
            active.add(entity_id)
    return active


def _lean_claim_closure_ids(lock: dict[str, Any], entity_id: str) -> list[str]:
    contracts = lock.get("entity_contracts")
    if not isinstance(contracts, dict) or not isinstance(contracts.get(entity_id), dict):
        raise ValidationError(f"frozen Lean plan has no contract for {entity_id}")
    closure: set[str] = set()
    pending = [entity_id]
    while pending:
        current = pending.pop()
        if current in closure:
            continue
        contract = contracts.get(current)
        if not isinstance(contract, dict):
            raise ValidationError(
                f"frozen dependency closure lacks an entity contract: {current}"
            )
        closure.add(current)
        dependencies = contract.get("depends_on", [])
        if not isinstance(dependencies, list):
            raise ValidationError(
                f"frozen Lean entity contract {current} has malformed depends_on"
            )
        pending.extend(
            dependency_id
            for dependency_id in dependencies
            if isinstance(dependency_id, str) and dependency_id
        )
    return sorted(closure)


def _lean_claim_closure_admission_snapshot(
    paths: ProjectPaths,
    lock: dict[str, Any],
    *,
    entity_id: str,
    allow_target_contract_drift: bool = False,
    review_target_only: bool = False,
) -> dict[str, Any]:
    """Capture the exact live manifests which a later claim will admit."""

    contracts = lock.get("entity_contracts")
    if not isinstance(contracts, dict):
        raise ValidationError("frozen Lean plan lacks entity_contracts")
    closure_ids = (
        [entity_id]
        if review_target_only
        else _lean_claim_closure_ids(lock, entity_id)
    )
    manifests: dict[str, dict[str, str]] = {}
    drifted: list[str] = []
    for closure_entity_id in closure_ids:
        contract = contracts[closure_entity_id]
        manifest_relative = contract.get("manifest")
        if not isinstance(manifest_relative, str) or not manifest_relative:
            raise ValidationError(
                f"frozen entity contract {closure_entity_id} lacks a manifest"
            )
        manifest_path = resolve_inside(paths.root, manifest_relative, must_exist=True)
        manifest = load_json_stable(manifest_path)
        if not isinstance(manifest, dict) or manifest.get("entity_id") != closure_entity_id:
            raise ValidationError(
                f"live gate manifest does not define {closure_entity_id}"
            )
        # Frozen ``manifest_sha256`` is the byte hash of the reviewed artifact,
        # not a hash of an in-memory JSON reserialization.  Using canonical
        # bytes here made formatting-valid legacy manifests look drifted even
        # though coverage and the frozen lock agreed on their exact file hash.
        live_sha256 = sha256_file(manifest_path)
        live_contract_sha256 = _manifest_contract_sha256(manifest)
        manifests[closure_entity_id] = {
            "manifest": manifest_relative,
            "manifest_sha256": live_sha256,
            "manifest_contract_sha256": live_contract_sha256,
        }
        exact_current = live_sha256 == contract.get("manifest_sha256")
        contract_current = (
            isinstance(contract.get("manifest_contract_sha256"), str)
            and live_contract_sha256 == contract.get("manifest_contract_sha256")
        )
        # Exact file identity is already stronger than the normalized contract
        # identity.  Older/current frozen rows may intentionally omit the
        # optional manifest_contract_sha256, so requiring both made every such
        # honest review disappear between `next` selection and reservation.
        # Conversely contract identity permits only presentation/attestation
        # refreshes, which is exactly what review admission is designed for.
        manifest_current = exact_current or contract_current
        if not manifest_current and not (
            allow_target_contract_drift and closure_entity_id == entity_id
        ):
            drifted.append(closure_entity_id)
    if drifted:
        raise ValidationError(
            "Lean next admission rejected manifest drift inside the frozen claim closure: "
            + ", ".join(drifted)
        )
    semantic_components: dict[str, str] = {}
    locked_component_hashes = lock.get("semantic_component_sha256s")
    if isinstance(locked_component_hashes, dict):
        relevant_component_ids = sorted(
            {
                component_id
                for closure_entity_id in closure_ids
                if not (
                    allow_target_contract_drift
                    and closure_entity_id == entity_id
                )
                for component_id in contracts[closure_entity_id].get(
                    "semantic_component_closure_ids", []
                )
                if isinstance(component_id, str) and component_id
            }
        )
        if relevant_component_ids:
            current_component_hashes = _raw_semantic_component_hashes(
                _load_config(paths), set(relevant_component_ids)
            )
            component_drift = [
                component_id
                for component_id in relevant_component_ids
                if current_component_hashes.get(component_id)
                != locked_component_hashes.get(component_id)
            ]
            if component_drift:
                raise ValidationError(
                    "Lean next admission rejected semantic component drift inside the "
                    "frozen claim closure: "
                    + ", ".join(component_drift)
                )
            semantic_components = {
                component_id: current_component_hashes[component_id]
                for component_id in relevant_component_ids
            }
    fingerprint_payload = {
        "manifests": manifests,
        "semantic_components": semantic_components,
    }
    return {
        "entity_id": entity_id,
        "manifests": manifests,
        "semantic_components": semantic_components,
        "snapshot_sha256": sha256_json(fingerprint_payload),
    }


def _lean_next_claim_admission_snapshot(
    paths: ProjectPaths,
    lock: dict[str, Any],
    *,
    row: dict[str, Any],
) -> dict[str, Any]:
    """Bind every advertised route to the exact closure its claim will inspect."""

    entity_id = row.get("entity_id")
    if not isinstance(entity_id, str) or not entity_id:
        raise ValidationError("Lean next admission row lacks an entity_id")
    return _lean_claim_closure_admission_snapshot(
        paths,
        lock,
        entity_id=entity_id,
        allow_target_contract_drift=(
            _lean_next_allows_target_contract_drift(row)
        ),
        # Review ownership may ignore whether dependencies are kernel-only,
        # but the mutating claim still snapshots the full semantic closure.
        # Advertising only the parent let `next` emit REVIEW-READY rows which
        # `claim` immediately rejected for dependency manifest/component drift.
        review_target_only=False,
    )


def _lean_next_allows_target_contract_drift(row: dict[str, Any]) -> bool:
    """Permit only routes whose owned target contract is intentionally live."""

    routing_class = row.get("routing_class")
    return bool(
        routing_class == "decomposition"
        or (
            routing_class == "review"
            and row.get("correction_review_handoff_ready") is True
        )
    )


def _lean_frozen_plan_sha256(lock: dict[str, Any]) -> str:
    """Return the authoritative mathematical plan identity for a next ticket."""

    plan_sha256 = lock.get("plan_sha256")
    if not isinstance(plan_sha256, str) or re.fullmatch(
        r"[0-9a-f]{64}", plan_sha256
    ) is None:
        raise ValidationError(
            "frozen Lean plan lacks a valid plan_sha256 for work-next admission"
        )
    return plan_sha256


def _write_lean_next_reservations(
    paths: ProjectPaths, reservations: dict[str, dict[str, Any]]
) -> None:
    atomic_write_batch(
        {
            _lean_next_reservations_path(paths): canonical_bytes(
                {
                    "schema_version": LEAN_NEXT_RESERVATION_SCHEMA_VERSION,
                    "reservations": dict(sorted(reservations.items())),
                }
            )
        }
    )


def _clear_lean_next_reservation(paths: ProjectPaths, entity_id: str) -> None:
    with registry_lock(_lean_next_reservations_lock_path(paths)):
        payload = _load_lean_next_reservations(paths)
        reservations = _active_lean_next_reservations(
            payload, now=datetime.now(timezone.utc)
        )
        if reservations.pop(entity_id, None) is not None or reservations != payload.get(
            "reservations", {}
        ):
            _write_lean_next_reservations(paths, reservations)


def _begin_lean_claim_reservation(
    paths: ProjectPaths,
    *,
    entity_id: str,
    agent_id: str,
    mode: str,
) -> str:
    """Publish provisional scheduler ownership before the long claim preflight.

    This is not mathematical ownership: ``claim_lean_entity`` remains the only
    authoritative claim transaction.  It merely prevents a second ordinary
    claimant from running the same multi-minute preflight.  Correction claims
    may replace it so a stale soft reservation can never block quarantine.
    """

    with registry_lock(_lean_next_reservations_lock_path(paths)):
        now = datetime.now(timezone.utc)
        payload = _load_lean_next_reservations(paths)
        reservations = _active_lean_next_reservations(payload, now=now)
        existing = reservations.get(entity_id)
        if isinstance(existing, dict) and mode != "correction":
            provisional_agent = existing.get("claim_agent_id")
            requester_id = existing.get("requester_id")
            if isinstance(provisional_agent, str) and provisional_agent != agent_id:
                raise ValidationError(
                    f"Lean work node {entity_id} has a provisional claim by "
                    f"{provisional_agent}; wait for its admission result or reservation expiry"
                )
            if (
                not provisional_agent
                and isinstance(requester_id, str)
                and requester_id
                and not requester_id.startswith("anonymous-pid-")
                and requester_id != agent_id
            ):
                raise ValidationError(
                    f"Lean work node {entity_id} is reserved for requester {requester_id}"
                )
            expected_snapshot = existing.get("claim_admission_snapshot")
            if isinstance(expected_snapshot, dict):
                config = _load_config(paths)
                current_lock = load_json_stable(config.plan_lock_path)
                if not isinstance(current_lock, dict):
                    raise ValidationError("frozen Lean plan is unavailable for claim admission")
                expected_plan_sha256 = existing.get("plan_sha256")
                try:
                    current_plan_sha256 = _lean_frozen_plan_sha256(current_lock)
                except Exception:
                    reservations.pop(entity_id, None)
                    _write_lean_next_reservations(paths, reservations)
                    raise
                try:
                    current_snapshot = _lean_next_claim_admission_snapshot(
                        paths,
                        current_lock,
                        row={**existing, "entity_id": entity_id},
                    )
                except Exception:
                    reservations.pop(entity_id, None)
                    _write_lean_next_reservations(paths, reservations)
                    raise
                if not isinstance(expected_plan_sha256, str):
                    reservations.pop(entity_id, None)
                    _write_lean_next_reservations(paths, reservations)
                    raise ValidationError(
                        f"Lean next reservation for {entity_id} lacked an exact "
                        "frozen plan identity; rerun lean work next"
                    )
                if expected_plan_sha256 != current_plan_sha256:
                    if current_snapshot.get("snapshot_sha256") != expected_snapshot.get(
                        "snapshot_sha256"
                    ):
                        reservations.pop(entity_id, None)
                        _write_lean_next_reservations(paths, reservations)
                        raise ValidationError(
                            f"Lean next reservation admission snapshot drifted for "
                            f"{entity_id}; rerun lean work next"
                        )
                    # An unrelated scoped reconcile may advance the global plan
                    # identity between `work next` and `work claim`.  The exact
                    # target/dependency/component snapshot is the authoritative
                    # CAS boundary, so rebind this requester's ticket in place
                    # rather than forcing it to wait for the soft-reservation TTL.
                    existing = {
                        **existing,
                        "claim_admission_snapshot": current_snapshot,
                        "plan_sha256": current_plan_sha256,
                        "plan_frozen_at": current_lock.get("frozen_at"),
                    }
                    reservations[entity_id] = existing
                    _write_lean_next_reservations(paths, reservations)
                if current_snapshot.get("snapshot_sha256") != expected_snapshot.get(
                    "snapshot_sha256"
                ):
                    reservations.pop(entity_id, None)
                    _write_lean_next_reservations(paths, reservations)
                    raise ValidationError(
                        f"Lean next reservation admission snapshot drifted for {entity_id}; "
                        "rerun lean work next"
                    )
        started_at = now.isoformat()
        expires_at = now + timedelta(seconds=LEAN_CLAIM_PROVISIONAL_SECONDS)
        if isinstance(existing, dict):
            existing_expiry = _parse_lean_next_reservation_time(
                existing.get("expires_at"), field="expires_at"
            )
            expires_at = max(expires_at, existing_expiry)
        reservation = {
            **(existing if isinstance(existing, dict) else {}),
            "entity_id": entity_id,
            "routing_class": (
                existing.get("routing_class", mode)
                if isinstance(existing, dict)
                else mode
            ),
            "work_mode": mode,
            "requester_id": (
                existing.get("requester_id", agent_id)
                if isinstance(existing, dict) and mode != "correction"
                else agent_id
            ),
            "reserved_at": (
                existing.get("reserved_at", started_at)
                if isinstance(existing, dict)
                else started_at
            ),
            "expires_at": expires_at.isoformat(),
            "claim_agent_id": agent_id,
            "claim_mode": mode,
            "claim_started_at": started_at,
        }
        reservations[entity_id] = reservation
        _write_lean_next_reservations(paths, reservations)
        return started_at


def _finish_lean_claim_reservation(
    paths: ProjectPaths,
    *,
    entity_id: str,
    agent_id: str,
    claim_started_at: str,
) -> None:
    """Remove only the exact provisional row created by this claimant."""

    with registry_lock(_lean_next_reservations_lock_path(paths)):
        payload = _load_lean_next_reservations(paths)
        reservations = _active_lean_next_reservations(
            payload, now=datetime.now(timezone.utc)
        )
        row = reservations.get(entity_id)
        if isinstance(row, dict) and (
            row.get("claim_agent_id") == agent_id
            and row.get("claim_started_at") == claim_started_at
        ):
            reservations.pop(entity_id, None)
        if reservations != payload.get("reservations", {}):
            _write_lean_next_reservations(paths, reservations)


def _validated_claim_reservation_entity_id(
    claim_row: dict[str, Any], *, requested_entity_id: str
) -> str:
    """Clear a soft reservation only after the exact authoritative claim succeeds."""

    if claim_row.get("entity_id") != requested_entity_id:
        raise ValidationError(
            "successful Lean claim returned a different entity; preserve the soft "
            f"reservation for {requested_entity_id}"
        )
    return requested_entity_id


def run_lean_next_reservation_self_check() -> None:
    """Keep scheduler reservations long enough without treating them as ownership."""

    if not 30 <= LEAN_NEXT_RESERVATION_SECONDS <= 120:
        raise ValidationError(
            "Lean work-next default reservation must be a short anti-collision ticket"
        )
    if not _lean_next_allows_target_contract_drift(
        {
            "routing_class": "review",
            "correction_review_handoff_ready": True,
        }
    ):
        raise ValidationError(
            "Lean correction review handoff did not admit its corrected live target"
        )
    for forbidden_route in (
        {"routing_class": "review"},
        {"routing_class": "kernelization"},
        {
            "routing_class": "kernelization",
            "correction_review_handoff_ready": True,
        },
    ):
        if _lean_next_allows_target_contract_drift(forbidden_route):
            raise ValidationError(
                "Lean next target-drift exception escaped correction review handoff"
            )
    now = datetime(2026, 1, 1, tzinfo=timezone.utc)
    payload = {
        "schema_version": LEAN_NEXT_RESERVATION_SCHEMA_VERSION,
        "reservations": {
            "ACTIVE": {
                "entity_id": "ACTIVE",
                "reserved_at": now.isoformat(),
                "expires_at": (
                    now + timedelta(seconds=LEAN_NEXT_RESERVATION_SECONDS)
                ).isoformat(),
            },
            "EXPIRED": {
                "entity_id": "EXPIRED",
                "reserved_at": (now - timedelta(seconds=2)).isoformat(),
                "expires_at": (now - timedelta(seconds=1)).isoformat(),
            },
        },
    }
    if set(_active_lean_next_reservations(payload, now=now)) != {"ACTIVE"}:
        raise ValidationError(
            "Lean work-next reservations did not expire independently of claim ownership"
        )
    refresh_rows = {
        "OWN-SOFT": {"requester_id": "agent"},
        "OWN-PROVISIONAL": {
            "requester_id": "agent",
            "claim_agent_id": "agent",
        },
        "OTHER-SOFT": {"requester_id": "other"},
    }
    refreshed = _drop_requester_soft_lean_next_reservations(
        refresh_rows, requester_id="agent"
    )
    if set(refreshed) != {"OTHER-SOFT", "OWN-PROVISIONAL"}:
        raise ValidationError(
            "Lean work-next requester refresh hid work or displaced another owner"
        )
    if (
        _validated_claim_reservation_entity_id(
            {"entity_id": "ACTIVE"}, requested_entity_id="ACTIVE"
        )
        != "ACTIVE"
    ):
        raise ValidationError("successful exact claim did not authorize reservation clear")
    try:
        _validated_claim_reservation_entity_id(
            {"entity_id": "OTHER"}, requested_entity_id="ACTIVE"
        )
    except ValidationError:
        pass
    else:
        raise ValidationError(
            "mismatched claim result incorrectly authorized reservation clear"
        )

    with tempfile.TemporaryDirectory(
        prefix="proof-engine-next-admission-self-check-"
    ) as raw_temp:
        root = Path(raw_temp).resolve()

        class SelfCheckPaths:
            pass

        paths = SelfCheckPaths()
        paths.root = root
        paths.engine_dir = root / ".proof-engine"
        paths.generated_dir = paths.engine_dir / "generated"
        config = SelfCheckPaths()
        config.entity_claims_path = paths.engine_dir / "data" / "claims.json"
        config.plan_lock_path = paths.engine_dir / "data" / "plan-lock.json"
        (root / "lean").mkdir(parents=True)
        (root / ".git").mkdir()
        atomic_write_batch(
            {
                paths.engine_dir / "lean.json": canonical_bytes(
                    {
                        "schema_version": 1,
                        "lean_root": "lean",
                        "git_root": ".",
                        "include_globs": ["**/*.lean"],
                        "root_modules": ["Root"],
                        "require_explicit_gate_kinds": True,
                        "entity_status": "data/status.json",
                        "entity_claims": "data/claims.json",
                        "semantic_components": "data/components.json",
                        "plan_lock": "data/plan-lock.json",
                    }
                )
            }
        )

        active_expiry = (now + timedelta(minutes=30)).isoformat()
        expired_expiry = (now - timedelta(seconds=1)).isoformat()
        atomic_write_batch(
            {
                config.entity_claims_path: canonical_bytes(
                    {
                        "schema_version": 1,
                        "claims": {
                            "CLAIMED": {
                                "entity_id": "CLAIMED",
                                "expires_at": active_expiry,
                            },
                            "EXPIRED": {
                                "entity_id": "EXPIRED",
                                "expires_at": expired_expiry,
                            },
                        },
                    }
                )
            }
        )
        if _active_authoritative_lean_claim_entity_ids(config, now=now) != {
            "CLAIMED"
        }:
            raise ValidationError(
                "Lean work-next final owner snapshot advertised stale claimed work"
            )

        target_manifest = root / "Target" / "gate.json"
        dependency_manifest = root / "Dependency" / "gate.json"
        target_payload = {"schema_version": 3, "entity_id": "TARGET"}
        dependency_payload = {"schema_version": 3, "entity_id": "DEPENDENCY"}
        review_cases = (
            ("CLEAN-WU-REVIEW", False, []),
            (
                "DIRTY-D2-REVIEW",
                True,
                ["Gate/DECOMPOSITION_REVIEW.md"],
            ),
            ("SCHUR-REVIEW", False, []),
        )
        review_payloads = {
            entity_id: {"schema_version": 3, "entity_id": entity_id}
            for entity_id, _, _ in review_cases
        }
        review_manifests = {
            entity_id: root / entity_id / "gate.json"
            for entity_id, _, _ in review_cases
        }
        atomic_write_batch(
            {
                target_manifest: canonical_bytes(target_payload),
                dependency_manifest: canonical_bytes(dependency_payload),
                **{
                    review_manifests[entity_id]: canonical_bytes(payload)
                    for entity_id, payload in review_payloads.items()
                },
            }
        )
        lock = {
            "frozen_at": now.isoformat(),
            "plan_sha256": "a" * 64,
            "entity_contracts": {
                "TARGET": {
                    "manifest": "Target/gate.json",
                    "manifest_sha256": sha256_json(target_payload),
                    "manifest_contract_sha256": _manifest_contract_sha256(
                        target_payload
                    ),
                    "depends_on": ["DEPENDENCY"],
                },
                "DEPENDENCY": {
                    "manifest": "Dependency/gate.json",
                    "manifest_sha256": sha256_json(dependency_payload),
                    "manifest_contract_sha256": _manifest_contract_sha256(
                        dependency_payload
                    ),
                    "depends_on": [],
                },
                **{
                    entity_id: {
                        "manifest": f"{entity_id}/gate.json",
                        "manifest_sha256": sha256_json(review_payloads[entity_id]),
                        "manifest_contract_sha256": _manifest_contract_sha256(
                            review_payloads[entity_id]
                        ),
                        "depends_on": ["DEPENDENCY"],
                    }
                    for entity_id, _, _ in review_cases
                },
            },
        }
        snapshot = _lean_claim_closure_admission_snapshot(
            paths, lock, entity_id="TARGET"
        )
        dependency_payload["mathematical_definition"] = {"statement": "drift"}
        atomic_write_batch(
            {dependency_manifest: canonical_bytes(dependency_payload)}
        )
        try:
            _lean_claim_closure_admission_snapshot(
                paths, lock, entity_id="TARGET"
            )
        except ValidationError:
            pass
        else:
            raise ValidationError(
                "Lean work-next admitted manifest drift inside the claim closure"
            )

        atomic_write_batch(
            {dependency_manifest: canonical_bytes({
                "schema_version": 3,
                "entity_id": "DEPENDENCY",
            })}
        )

        for entity_id, git_dirty, git_dirty_paths in review_cases:
            review_snapshot = _lean_next_claim_admission_snapshot(
                paths,
                lock,
                row={
                    "entity_id": entity_id,
                    "routing_class": "review",
                    "work_mode": "review",
                    "git_dirty": git_dirty,
                    "git_dirty_paths": git_dirty_paths,
                },
            )
            if set(review_snapshot.get("manifests", {})) != {
                entity_id,
                "DEPENDENCY",
            }:
                raise ValidationError(
                    "Lean work-next review admission did not bind the full claim "
                    f"closure for {entity_id}"
                )

        review_payloads["CLEAN-WU-REVIEW"]["mathematical_definition"] = {
            "statement": "drift"
        }
        atomic_write_batch(
            {
                review_manifests["CLEAN-WU-REVIEW"]: canonical_bytes(
                    review_payloads["CLEAN-WU-REVIEW"]
                )
            }
        )
        try:
            _lean_next_claim_admission_snapshot(
                paths,
                lock,
                row={
                    "entity_id": "CLEAN-WU-REVIEW",
                    "routing_class": "review",
                    "work_mode": "review",
                },
            )
        except ValidationError:
            pass
        else:
            raise ValidationError(
                "Lean work-next review admission accepted a drifted parent target"
            )

        atomic_write_batch(
            {dependency_manifest: canonical_bytes({
                "schema_version": 3,
                "entity_id": "DEPENDENCY",
            })}
        )
        target_payload["mathematical_definition"] = {"statement": "corrected"}
        atomic_write_batch({target_manifest: canonical_bytes(target_payload)})
        try:
            _lean_claim_closure_admission_snapshot(
                paths, lock, entity_id="TARGET"
            )
        except ValidationError:
            pass
        else:
            raise ValidationError(
                "ordinary Lean review admitted a live target contract drift"
            )
        corrected_snapshot = _lean_claim_closure_admission_snapshot(
            paths,
            lock,
            entity_id="TARGET",
            allow_target_contract_drift=True,
        )
        if corrected_snapshot.get("manifests", {}).get("TARGET", {}).get(
            "manifest_sha256"
        ) != sha256_json(target_payload):
            raise ValidationError(
                "Lean correction review handoff did not bind corrected target bytes"
            )
        atomic_write_batch(
            {dependency_manifest: canonical_bytes(dependency_payload)}
        )
        try:
            _lean_claim_closure_admission_snapshot(
                paths,
                lock,
                entity_id="TARGET",
                allow_target_contract_drift=True,
            )
        except ValidationError:
            pass
        else:
            raise ValidationError(
                "Lean correction review handoff admitted dependency closure drift"
            )

        atomic_write_batch(
            {dependency_manifest: canonical_bytes({
                "schema_version": 3,
                "entity_id": "DEPENDENCY",
            })}
        )

        # A compatibility refresh may advance frozen_at without changing the
        # exact mathematical plan.  Model the ticket written by `next`, then
        # require `begin` to accept that stable plan identity without rewriting
        # or migrating the lock.  A genuine plan-hash change must instead clear
        # the ticket and fail closed before claim admission.
        completed_at = datetime.now(timezone.utc)
        ticket_snapshot = _lean_next_claim_admission_snapshot(
            paths,
            lock,
            row={
                "entity_id": "TARGET",
                "routing_class": "review",
                "work_mode": "review",
                "correction_review_handoff_ready": True,
            },
        )
        ticket_row = {
            "entity_id": "TARGET",
            "routing_class": "review",
            "work_mode": "review",
            "requester_id": "plan-agent",
            "reserved_at": completed_at.isoformat(),
            "expires_at": (
                completed_at + timedelta(seconds=LEAN_NEXT_RESERVATION_SECONDS)
            ).isoformat(),
            "correction_review_handoff_ready": True,
            "claim_admission_snapshot": ticket_snapshot,
            "plan_sha256": lock["plan_sha256"],
            "plan_frozen_at": lock["frozen_at"],
        }
        compatible_lock = {
            **lock,
            "frozen_at": (completed_at + timedelta(seconds=1)).isoformat(),
        }
        atomic_write_batch(
            {config.plan_lock_path: canonical_bytes(compatible_lock)}
        )
        compatible_lock_bytes = config.plan_lock_path.read_bytes()
        _write_lean_next_reservations(paths, {"TARGET": ticket_row})
        stable_token = _begin_lean_claim_reservation(
            paths,
            entity_id="TARGET",
            agent_id="plan-agent",
            mode="review",
        )
        if config.plan_lock_path.read_bytes() != compatible_lock_bytes:
            raise ValidationError(
                "Lean claim begin migrated a compatible frozen plan before admission"
            )
        _finish_lean_claim_reservation(
            paths,
            entity_id="TARGET",
            agent_id="plan-agent",
            claim_started_at=stable_token,
        )

        _write_lean_next_reservations(paths, {"TARGET": ticket_row})
        changed_lock = {**compatible_lock, "plan_sha256": "b" * 64}
        atomic_write_batch({config.plan_lock_path: canonical_bytes(changed_lock)})
        changed_lock_bytes = config.plan_lock_path.read_bytes()
        rebased_token = _begin_lean_claim_reservation(
            paths,
            entity_id="TARGET",
            agent_id="plan-agent",
            mode="review",
        )
        rebased_row = _active_lean_next_reservations(
            _load_lean_next_reservations(paths), now=datetime.now(timezone.utc)
        ).get("TARGET")
        if not isinstance(rebased_row, dict) or rebased_row.get("plan_sha256") != "b" * 64:
            raise ValidationError(
                "Lean claim begin did not rebase an ambient-plan reservation"
            )
        if config.plan_lock_path.read_bytes() != changed_lock_bytes:
            raise ValidationError(
                "Lean claim begin rewrote an ambiently advanced frozen plan"
            )
        _finish_lean_claim_reservation(
            paths,
            entity_id="TARGET",
            agent_id="plan-agent",
            claim_started_at=rebased_token,
        )

        drifted_dependency_payload = {
            "schema_version": 3,
            "entity_id": "DEPENDENCY",
            "mathematical_definition": {"statement": "true drift"},
        }
        atomic_write_batch(
            {dependency_manifest: canonical_bytes(drifted_dependency_payload)}
        )
        _write_lean_next_reservations(paths, {"TARGET": ticket_row})
        try:
            _begin_lean_claim_reservation(
                paths,
                entity_id="TARGET",
                agent_id="plan-agent",
                mode="review",
            )
        except ValidationError:
            pass
        else:
            raise ValidationError(
                "Lean claim begin admitted true closure drift after an ambient plan advance"
            )
        if "TARGET" in _active_lean_next_reservations(
            _load_lean_next_reservations(paths), now=datetime.now(timezone.utc)
        ):
            raise ValidationError(
                "Lean claim begin retained a reservation with true closure drift"
            )
        atomic_write_batch(
            {dependency_manifest: canonical_bytes({
                "schema_version": 3,
                "entity_id": "DEPENDENCY",
            })}
        )

        atomic_write_batch(
            {config.plan_lock_path: canonical_bytes(compatible_lock)}
        )
        compatible_lock_bytes = config.plan_lock_path.read_bytes()
        legacy_ticket_row = {
            key: value for key, value in ticket_row.items() if key != "plan_sha256"
        }
        _write_lean_next_reservations(paths, {"TARGET": legacy_ticket_row})
        try:
            _begin_lean_claim_reservation(
                paths,
                entity_id="TARGET",
                agent_id="plan-agent",
                mode="review",
            )
        except ValidationError:
            pass
        else:
            raise ValidationError(
                "Lean claim begin admitted a legacy ticket without an exact plan identity"
            )
        if "TARGET" in _active_lean_next_reservations(
            _load_lean_next_reservations(paths), now=datetime.now(timezone.utc)
        ):
            raise ValidationError(
                "Lean claim begin retained a legacy ticket without an exact plan identity"
            )
        if config.plan_lock_path.read_bytes() != compatible_lock_bytes:
            raise ValidationError(
                "Lean claim begin migrated the frozen plan while rejecting a legacy ticket"
            )

        # Model a frontier which took longer than the old soft TTL: the
        # reservation is created at completion, then the first claimant binds
        # provisional ownership before its slow preflight.  A competitor must
        # fail immediately, while correction may replace the provisional row.
        completed_at = datetime.now(timezone.utc)
        _write_lean_next_reservations(
            paths,
            {
                "SLOW": {
                    "entity_id": "SLOW",
                    "routing_class": "review",
                    "work_mode": "review",
                    "requester_id": "anonymous-pid-self-check",
                    "reserved_at": completed_at.isoformat(),
                    "expires_at": (
                        completed_at + timedelta(seconds=LEAN_NEXT_RESERVATION_SECONDS)
                    ).isoformat(),
                }
            },
        )
        first_token = _begin_lean_claim_reservation(
            paths, entity_id="SLOW", agent_id="agent-a", mode="review"
        )
        try:
            _begin_lean_claim_reservation(
                paths, entity_id="SLOW", agent_id="agent-b", mode="review"
            )
        except ValidationError:
            pass
        else:
            raise ValidationError(
                "Lean provisional claim reservation admitted a competing slow preflight"
            )
        correction_token = _begin_lean_claim_reservation(
            paths, entity_id="SLOW", agent_id="corrector", mode="correction"
        )
        _finish_lean_claim_reservation(
            paths,
            entity_id="SLOW",
            agent_id="agent-a",
            claim_started_at=first_token,
        )
        retained = _active_lean_next_reservations(
            _load_lean_next_reservations(paths), now=datetime.now(timezone.utc)
        ).get("SLOW")
        if not isinstance(retained, dict) or retained.get("claim_agent_id") != "corrector":
            raise ValidationError(
                "a stale claimant cleared correction provisional ownership"
            )
        _finish_lean_claim_reservation(
            paths,
            entity_id="SLOW",
            agent_id="corrector",
            claim_started_at=correction_token,
        )
        if "SLOW" in _active_lean_next_reservations(
            _load_lean_next_reservations(paths), now=datetime.now(timezone.utc)
        ):
            raise ValidationError("exact provisional claim reservation did not clear")
        if not isinstance(snapshot.get("snapshot_sha256"), str):
            raise ValidationError("Lean next claim-closure snapshot lacks a fingerprint")


def _lean_work_package_fields(
    row: dict[str, Any], *, work_mode: str
) -> dict[str, str]:
    """Describe the enforced end-to-end work unit, not a disposable phase."""

    if work_mode == "correction":
        return {
            "work_package": "correction-chain",
            "work_package_terminal": (
                "corrected contract independently reviewed, then same owner "
                "resumed in decomposition/review/kernelization or entity retired"
            ),
        }
    if work_mode == "review":
        if row.get("correction_review_handoff_ready") is True:
            return {
                "work_package": "independent-correction-review",
                "work_package_terminal": (
                    "handoff attested and returned to the exact correcting owner"
                ),
            }
        return {
            "work_package": "review-to-implementation",
            "work_package_terminal": (
                "current attestation published, then same reviewer kernelizes "
                "or retains one dependency corridor"
            ),
        }
    if work_mode in {"decomposition", "expansion"}:
        return {
            "work_package": "recursive-decomposition-subtree",
            "work_package_terminal": (
                "all newly exposed descendants atomized, parent transitioned, "
                "and scoped milestone sealed"
            ),
        }
    if row.get("review_inline_kernelization") is True:
        return {
            "work_package": "review-and-kernelization",
            "work_package_terminal": (
                "attestation published before preflight and exact Gate promoted "
                "kernel-only or escalated in place"
            ),
        }
    return {
        "work_package": "kernel-corridor",
        "work_package_terminal": (
            "current dependency-first corridor window promoted or an exact "
            "correction/expansion boundary recorded"
        ),
    }


def _select_lean_work_next_rows(
    coverage: dict[str, Any],
    *,
    limit: int,
    requester_id: str | None = None,
    explicit_readiness_field: str | None = None,
    requested_work_mode: str | None = None,
    excluded_entity_ids: set[str] | None = None,
    frozen_root_reachable_entity_ids: set[str] | None = None,
) -> list[dict[str, Any]]:
    """Select a deterministic mixed scheduler batch from one coverage snapshot."""

    excluded = excluded_entity_ids or set()

    def mode_allowed(work_mode: str) -> bool:
        return requested_work_mode is None or work_mode == requested_work_mode

    def root_chain_priority_key(row: dict[str, Any]) -> tuple[Any, ...]:
        """Prefer the highest corridor and the work that unlocks it longest."""

        distant = len(coverage.get("entities", [])) + 1
        endpoint = row.get("root_chain_endpoint_distance")
        own_distance = row.get("root_distance")
        unlock_length = row.get("root_chain_unlock_length", 0)
        return (
            endpoint if isinstance(endpoint, int) else distant,
            own_distance if isinstance(own_distance, int) else distant,
            -unlock_length if isinstance(unlock_length, int) else 0,
            -int(row.get("root_direct_consumer_count", 0) or 0),
        )

    def root_chain_key(row: dict[str, Any]) -> tuple[Any, ...]:
        return (*root_chain_priority_key(row), str(row.get("entity_id", "")))

    def frozen_root_reachable(row: dict[str, Any]) -> bool:
        entity_id = row.get("entity_id")
        return bool(
            isinstance(entity_id, str)
            and (
                frozen_root_reachable_entity_ids is None
                or entity_id in frozen_root_reachable_entity_ids
            )
        )

    def ready_rows(readiness_field: str) -> list[dict[str, Any]]:
        selected = [
            row
            for row in coverage["entities"]
            if row["root_reachable"]
            and frozen_root_reachable(row)
            and row["coverage_state"] == "unclaimed"
            and row.get("entity_id") not in excluded
            and row[readiness_field]
            and (
                readiness_field != "review_ready"
                or row.get("review_claim_ready", row["review_ready"])
            )
            and not (
                readiness_field == "review_ready"
                and row.get("correction_review_handoff_ready") is True
                and isinstance(requester_id, str)
                and requester_id
                == row.get("correction_review_handoff_corrected_by")
            )
            and (
                (
                    readiness_field == "review_ready"
                    and row.get("direct_claims") == []
                    and (
                        (
                            row.get("state") == "open"
                            and row.get("frozen_manifest_current") is True
                            and row.get("frozen_manifest_contract_current") is True
                        )
                        or (
                            row.get("state") == "needs-correction"
                            and row.get("correction_review_handoff_ready") is True
                        )
                    )
                )
                or (
                    readiness_field != "review_ready"
                    and row.get("claim_admission_ready") is True
                    and not row.get("claim_admission_blockers")
                )
            )
        ]
        if readiness_field == "review_ready":
            selected.sort(key=root_chain_key)
        return selected

    if explicit_readiness_field is not None:
        rows = ready_rows(explicit_readiness_field)[:limit]
        work_mode = (
            "review"
            if explicit_readiness_field == "review_ready"
            else "kernelization"
        )
        rows = [
            {
                **row,
                # Preflight readiness is only a filter inside kernelization;
                # it never creates a separately owned preflight task.
                "routing_class": (
                    "review"
                    if explicit_readiness_field == "review_ready"
                    else "kernelization"
                ),
                "work_mode": work_mode,
                **_lean_work_package_fields(row, work_mode=work_mode),
            }
            for row in rows
        ]
        rows = [row for row in rows if mode_allowed(str(row["work_mode"]))]
    else:
        entity_by_id = {
            row["entity_id"]: row
            for row in coverage["entities"]
            if isinstance(row.get("entity_id"), str)
        }
        routed: list[dict[str, Any]] = []
        seen: set[str] = set()

        def append_rows(
            candidates: list[dict[str, Any]],
            *,
            routing_class: str,
            work_mode: str,
            max_new: int | None = None,
        ) -> None:
            if not mode_allowed(work_mode):
                return
            added = 0
            for row in candidates:
                entity_id = row.get("entity_id")
                if not isinstance(entity_id, str) or entity_id in seen:
                    continue
                routed.append(
                    {
                        **row,
                        "routing_class": routing_class,
                        "work_mode": work_mode,
                        **_lean_work_package_fields(row, work_mode=work_mode),
                    }
                )
                seen.add(entity_id)
                added += 1
                if len(routed) >= limit:
                    return
                if max_new is not None and added >= max_new:
                    return

        # Contract errors lead the queue but do not globally block independent
        # work.  A soft-reserved correction therefore lets concurrent workers
        # continue to kernelization or review instead of idling.
        correction_backlog_ids = coverage.get(
            "unclaimed_root_needs_correction_entity_ids", []
        )
        correction_order = {
            entity_id: index
            for index, entity_id in enumerate(correction_backlog_ids)
            if isinstance(entity_id, str)
        }
        correction_rows = sorted([
            entity_by_id[entity_id]
            for entity_id in correction_backlog_ids
            if entity_id in entity_by_id
            and entity_id not in excluded
            and frozen_root_reachable(entity_by_id[entity_id])
            and entity_by_id[entity_id].get("coverage_state") == "unclaimed"
            and (
                not entity_by_id[entity_id].get(
                    "correction_review_handoff_error"
                )
                or (
                    isinstance(requester_id, str)
                    and requester_id
                    == entity_by_id[entity_id].get(
                        "correction_review_handoff_corrected_by"
                    )
                )
            )
            and not entity_by_id[entity_id].get(
                "correction_review_handoff_ready", False
            )
            and entity_by_id[entity_id].get(
                "correction_review_handoff_state"
            )
            != "awaiting-independent-review"
            and (
                entity_by_id[entity_id].get(
                    "correction_review_handoff_state"
                )
                != "independently-attested"
                or (
                    isinstance(requester_id, str)
                    and requester_id
                    == entity_by_id[entity_id].get(
                        "correction_review_handoff_corrected_by"
                    )
                )
            )
        ], key=lambda row: (
            *root_chain_priority_key(row),
            correction_order.get(str(row.get("entity_id")), len(correction_order)),
        ))
        append_rows(
            correction_rows,
            routing_class="correction",
            work_mode="correction",
            max_new=1,
        )

        # Preflight is an internal phase of one kernelization owner, never an
        # independent handoff.  Prefer already-preflighted rows inside the same
        # kernelization queue without advertising a second work class.
        kernel_rows = sorted(
            ready_rows("claim_ready"),
            key=lambda row: (
                *root_chain_key(row),
                0 if row.get("preflight_ready") else 1,
            ),
        )

        # Expansion is currently empty in Twin Prime, but it remains a first-
        # class scheduler route.  A whole-parent decomposition claim owns the
        # recursive child scope and is safer than handing out sibling actions
        # independently.
        expansion_rows = sorted(
            (
                {
                    **row,
                    "claim_rebase_required": not bool(
                        row.get("frozen_manifest_current")
                    ),
                }
                for row in coverage["entities"]
                if row.get("root_reachable")
                and frozen_root_reachable(row)
                and row.get("state") == "open"
                and row.get("coverage_state") == "unclaimed"
                and row.get("gate_kind") == "expansion"
                and row.get("entity_id") not in excluded
            ),
            key=lambda row: (
                *root_chain_key(row),
                0 if row.get("unclaimed_action_ids") else 1,
            ),
        )
        phase_order = {"decomposition": 0, "kernelization": 1}
        corridor_rows = [
            ({**row, "routing_class": routing_class, "work_mode": work_mode})
            for candidates, routing_class, work_mode in (
                (expansion_rows, "decomposition", "decomposition"),
                (kernel_rows, "kernelization", "kernelization"),
            )
            for row in candidates
        ]
        corridor_rows.sort(
            key=lambda row: (
                *root_chain_priority_key(row),
                phase_order[row["routing_class"]],
                str(row.get("entity_id", "")),
            )
        )
        for row in corridor_rows:
            append_rows(
                [row],
                routing_class=row["routing_class"],
                work_mode=row["work_mode"],
            )
            if len(routed) >= limit:
                break
        rows = routed[:limit]
    return rows


def _context_owner_excluded_entity_ids(
    coverage: dict[str, Any], *, requester_id: str | None
) -> set[str]:
    """Keep reviewed work with the agent who already owns its context.

    Independent review is intentionally a short handoff, not a transfer of
    mathematical ownership.  Once that review is recorded, advertising the
    correction to another worker discards the warm proof context and also
    guarantees a later claim failure because correction admission accepts only
    ``corrected_by``.  Exclude such rows for every requester except that exact
    continuation owner.
    """

    excluded: set[str] = set()
    rows = [row for row in coverage.get("entities", []) if isinstance(row, dict)]
    descendant_owners: dict[str, set[str]] = {}
    for row in rows:
        continuity = row.get("owner_continuity")
        if not (
            isinstance(continuity, dict)
            and continuity.get("phase") in {
                "reviewed-awaiting-dependencies",
                "kernel-corridor-first-refusal",
            }
            and row.get("owner_continuity_active") is True
        ):
            continue
        owner = continuity.get("owner_agent_id")
        if not isinstance(owner, str) or not owner:
            continue
        for child_id in continuity.get("owned_subtree_entity_ids", []):
            if isinstance(child_id, str) and child_id:
                descendant_owners.setdefault(child_id, set()).add(owner)
    # Claim admission rejects a descendant covered by two different live
    # context owners.  The scheduler must apply the identical fail-closed
    # rule instead of advertising that descendant as CLAIM-READY to either
    # owner (or to an unrelated worker).
    conflicting_descendants = {
        entity_id
        for entity_id, owners in descendant_owners.items()
        if len(owners) > 1
    }
    excluded.update(conflicting_descendants)
    for row in rows:
        if not isinstance(row, dict):
            continue
        handoff_state = row.get("correction_review_handoff_state")
        # An awaiting correction review is deliberately handed to a different
        # agent.  Ancestor warm-owner continuity must not hide it from every
        # eligible independent reviewer.  After attestation, ownership again
        # returns exclusively to the original corrector below.
        if (
            handoff_state == "awaiting-independent-review"
            and row.get("correction_review_handoff_ready") is True
        ):
            continue
        if handoff_state == "independently-attested":
            owner = row.get("correction_review_handoff_corrected_by")
        else:
            continuity = row.get("owner_continuity")
            if not (
                isinstance(continuity, dict)
                and continuity.get("phase") in {
                    "reviewed-awaiting-dependencies",
                    "kernel-corridor-first-refusal",
                }
                and row.get("owner_continuity_active") is True
            ):
                owners = descendant_owners.get(str(row.get("entity_id")), set())
                owner = next(iter(owners)) if len(owners) == 1 else None
            else:
                owner = continuity.get("owner_agent_id")
        entity_id = row.get("entity_id")
        if (
            isinstance(owner, str)
            and owner
            and isinstance(entity_id, str)
            and entity_id
            and requester_id != owner
        ):
            excluded.add(entity_id)
    return excluded


def run_context_owner_routing_self_check() -> None:
    """Independent review returns work to the original correction owner."""

    coverage = {
        "entities": [
            {
                "entity_id": "CORRECTED",
                "correction_review_handoff_state": "independently-attested",
                "correction_review_handoff_corrected_by": "original-owner",
            },
            {
                "entity_id": "ORDINARY",
                "correction_review_handoff_state": None,
                "correction_review_handoff_corrected_by": None,
            },
            {
                "entity_id": "REVIEWED-PARENT",
                "owner_continuity": {
                    "phase": "reviewed-awaiting-dependencies",
                    "owner_agent_id": "original-owner",
                    "owned_subtree_entity_ids": ["OWNED-CHILD"],
                },
                "owner_continuity_active": True,
            },
            {
                "entity_id": "OWNED-CHILD",
                "owner_continuity": None,
                "owner_continuity_active": False,
            },
            {
                "entity_id": "SECOND-PARENT",
                "owner_continuity": {
                    "phase": "kernel-corridor-first-refusal",
                    "owner_agent_id": "second-owner",
                    "owned_subtree_entity_ids": ["OWNED-CHILD"],
                },
                "owner_continuity_active": True,
            },
        ]
    }
    original_excluded = _context_owner_excluded_entity_ids(
        coverage, requester_id="original-owner"
    )
    if original_excluded != {"OWNED-CHILD", "SECOND-PARENT"}:
        raise ValidationError(
            "conflicting context descendant was not excluded from its first owner"
        )
    if _context_owner_excluded_entity_ids(
        coverage, requester_id="unrelated-worker"
    ) != {
        "CORRECTED",
        "OWNED-CHILD",
        "REVIEWED-PARENT",
        "SECOND-PARENT",
    }:
        raise ValidationError("context continuation leaked to an unrelated worker")


def _frozen_root_reachable_entity_ids(lock: dict[str, Any]) -> set[str]:
    """Return the frozen claim universe admitted by the current lock.

    A compatibility generation may publish exact entity contracts while its
    frozen root contract still records the legacy dependency surface.  Its
    published compatibility ids and successfully migrated seeds are part of
    the frozen claim universe only when the same lock contains their exact
    entity contract.  Live reachability, manifest currency, ownership, and
    route readiness remain separate mandatory scheduler filters.
    """

    contracts = lock.get("entity_contracts")
    roots = lock.get("root_entities")
    if not isinstance(contracts, dict) or not isinstance(roots, list):
        raise ValidationError(
            "frozen Lean plan lacks root_entities or entity_contracts"
        )
    reachable: set[str] = set()
    pending = [root for root in roots if isinstance(root, str) and root]
    while pending:
        entity_id = pending.pop()
        if entity_id in reachable:
            continue
        contract = contracts.get(entity_id)
        if not isinstance(contract, dict):
            continue
        reachable.add(entity_id)
        dependencies = contract.get("depends_on", [])
        if not isinstance(dependencies, list):
            raise ValidationError(
                f"frozen Lean entity contract {entity_id} has malformed depends_on"
            )
        pending.extend(
            dependency_id
            for dependency_id in dependencies
            if isinstance(dependency_id, str) and dependency_id
        )
    if lock.get("claim_compatibility_generation") is True:
        migrated = lock.get("claim_scope_migrated_entities", [])
        compatibility = lock.get("compatibility_legacy_entity_ids", [])
        admitted = [
            entity_id
            for rows in (migrated, compatibility)
            if isinstance(rows, list)
            for entity_id in rows
        ]
        reachable.update(
            entity_id
            for entity_id in admitted
            if isinstance(entity_id, str)
            and entity_id
            and isinstance(contracts.get(entity_id), dict)
        )
    return reachable


def run_lean_work_next_frozen_root_self_check() -> None:
    """Reject stale cached CLAIM-READY rows outside the frozen root closure."""

    lock = {
        "root_entities": ["ROOT"],
        "claim_compatibility_generation": True,
        "claim_scope_migrated_entities": ["MIGRATED", "MISSING"],
        "compatibility_legacy_entity_ids": ["COMPATIBILITY_ONLY"],
        "entity_contracts": {
            "ROOT": {"depends_on": ["READY"]},
            "READY": {"depends_on": []},
            "STALE": {"depends_on": []},
            "MIGRATED": {"depends_on": []},
            "COMPATIBILITY_ONLY": {"depends_on": []},
        },
    }
    frozen_reachable = _frozen_root_reachable_entity_ids(lock)
    base_row = {
        "root_reachable": True,
        "coverage_state": "unclaimed",
        "claim_ready": True,
        "claim_admission_ready": True,
        "claim_admission_blockers": [],
        "preflight_ready": False,
        "review_ready": False,
        "state": "open",
        "frozen_manifest_current": True,
        "frozen_manifest_contract_current": True,
        "direct_claims": [],
        "gate_kind": "atomic",
    }
    coverage = {
        "entities": [
            {**base_row, "entity_id": "STALE"},
            {**base_row, "entity_id": "READY"},
            {**base_row, "entity_id": "MIGRATED"},
            {**base_row, "entity_id": "COMPATIBILITY_ONLY"},
            {**base_row, "entity_id": "MISSING"},
        ],
        "unclaimed_root_needs_correction_entity_ids": [],
    }
    rows = _select_lean_work_next_rows(
        coverage,
        limit=3,
        frozen_root_reachable_entity_ids=frozen_reachable,
    )
    selected = [row.get("entity_id") for row in rows]
    if selected != ["COMPATIBILITY_ONLY", "MIGRATED", "READY"]:
        raise ValidationError(
            "Lean work-next did not restrict CLAIM-READY rows to the frozen root "
            "closure plus successful scoped migrations"
        )

    lifecycle_rows = _select_lean_work_next_rows(
        {
            "entities": [
                {**base_row, "entity_id": "KERNEL"},
                {
                    **base_row,
                    "entity_id": "REVIEW",
                    "claim_ready": False,
                    "claim_admission_ready": False,
                    "review_ready": True,
                },
                {
                    **base_row,
                    "entity_id": "EXPAND",
                    "gate_kind": "expansion",
                    "claim_ready": False,
                    "claim_admission_ready": False,
                },
                {
                    **base_row,
                    "entity_id": "BROKEN-EXPAND",
                    "state": "needs-correction",
                    "gate_kind": "expansion",
                    "claim_ready": False,
                    "claim_admission_ready": False,
                },
                {
                    **base_row,
                    "entity_id": "BROKEN-CORRECT",
                    "state": "needs-correction",
                    "claim_ready": False,
                    "claim_admission_ready": False,
                    "correction_review_handoff_error": (
                        "contract correction review handoff requires exactly one "
                        "active error"
                    ),
                    "correction_review_handoff_corrected_by": "warm-corrector",
                },
                {
                    **base_row,
                    "entity_id": "CORRECT",
                    "state": "needs-correction",
                    "claim_ready": False,
                    "claim_admission_ready": False,
                },
            ],
            "unclaimed_root_needs_correction_entity_ids": [
                "BROKEN-CORRECT",
                "CORRECT",
            ],
        },
        limit=4,
        frozen_root_reachable_entity_ids={
            "CORRECT",
            "BROKEN-CORRECT",
            "BROKEN-EXPAND",
            "EXPAND",
            "KERNEL",
        },
    )
    lifecycle_route = [
        (row.get("entity_id"), row.get("work_mode")) for row in lifecycle_rows
    ]
    if lifecycle_route != [
        ("CORRECT", "correction"),
        ("EXPAND", "decomposition"),
        ("KERNEL", "kernelization"),
    ]:
        raise ValidationError(
            "Lean work-next lifecycle order is not correction -> expansion -> "
            f"kernelization: {lifecycle_route!r}"
        )
    expected_mode_targets = {
        "correction": "CORRECT",
        "decomposition": "EXPAND",
        "kernelization": "KERNEL",
    }
    for requested_mode, expected_entity_id in expected_mode_targets.items():
        mode_rows = _select_lean_work_next_rows(
            {
                "entities": [
                    row for row in lifecycle_rows
                ],
                "unclaimed_root_needs_correction_entity_ids": ["CORRECT"],
            },
            limit=4,
            requested_work_mode=requested_mode,
            frozen_root_reachable_entity_ids={
                "CORRECT", "EXPAND", "KERNEL"
            },
        )
        if [row.get("entity_id") for row in mode_rows] != [expected_entity_id]:
            raise ValidationError(
                f"Lean work-next --mode {requested_mode} leaked another lifecycle: "
                f"{[row.get('entity_id') for row in mode_rows]!r}"
            )
    warm_repair_rows = _select_lean_work_next_rows(
        {
            "entities": [
                {
                    **base_row,
                    "entity_id": "BROKEN-CORRECT",
                    "state": "needs-correction",
                    "claim_ready": False,
                    "claim_admission_ready": False,
                    "correction_review_handoff_error": "scope drifted",
                    "correction_review_handoff_corrected_by": "warm-corrector",
                }
            ],
            "unclaimed_root_needs_correction_entity_ids": ["BROKEN-CORRECT"],
        },
        limit=1,
        requester_id="warm-corrector",
        frozen_root_reachable_entity_ids={"BROKEN-CORRECT"},
    )
    if [row.get("entity_id") for row in warm_repair_rows] != ["BROKEN-CORRECT"]:
        raise ValidationError(
            "Lean work-next did not return a drifted correction handoff to its "
            "exact warm corrector"
        )

    corridor_priority_rows = _select_lean_work_next_rows(
        {
            "entities": [
                {
                    **base_row,
                    "entity_id": "UNRELATED-REVIEW",
                    "claim_ready": False,
                    "claim_admission_ready": False,
                    "review_ready": True,
                    "root_distance": 4,
                    "root_chain_endpoint_distance": 4,
                    "root_chain_unlock_length": 0,
                },
                {
                    **base_row,
                    "entity_id": "CRITICAL-KERNEL",
                    "root_distance": 3,
                    "root_chain_endpoint_distance": 0,
                    "root_chain_unlock_length": 3,
                },
            ],
            "unclaimed_root_needs_correction_entity_ids": [],
        },
        limit=1,
        frozen_root_reachable_entity_ids={
            "UNRELATED-REVIEW",
            "CRITICAL-KERNEL",
        },
    )
    if [row.get("entity_id") for row in corridor_priority_rows] != [
        "CRITICAL-KERNEL"
    ]:
        raise ValidationError(
            "Lean work-next fragmented a root-unlocking corridor by phase class"
        )

def _context_recommended_next_rows(
    paths: ProjectPaths,
    *,
    requester_id: str,
    limit: int,
    reservation_seconds: int,
    peek: bool,
    requested_work_mode: str | None = None,
) -> list[dict[str, Any]]:
    """Focused-admit and softly reserve one agent's nearby DAG work."""

    candidates = lean_agent_context_frontier(
        paths,
        agent_id=requester_id,
        limit=(max(limit, 2) if requested_work_mode is None else max(limit * 8, 16)),
    )
    if requested_work_mode is not None:
        candidates = [
            row
            for row in candidates
            if row.get("work_mode") == requested_work_mode
        ]
    if not candidates:
        return []
    config = _load_config(paths)
    lock = load_json_stable(config.plan_lock_path)
    if not isinstance(lock, dict):
        return []
    frozen_reachable = _frozen_root_reachable_entity_ids(lock)
    with registry_lock(_lean_next_reservations_lock_path(paths)):
        now = datetime.now(timezone.utc)
        payload = _load_lean_next_reservations(paths)
        reservations = _active_lean_next_reservations(payload, now=now)
        claimed = _active_authoritative_lean_claim_entity_ids(config, now=now)
        if not peek:
            reservations = _drop_requester_soft_lean_next_reservations(
                reservations, requester_id=requester_id
            )
        admitted: list[dict[str, Any]] = []
        for candidate in candidates:
            entity_id = candidate.get("entity_id")
            if (
                not isinstance(entity_id, str)
                or entity_id not in frozen_reachable
                or entity_id in claimed
            ):
                continue
            reservation = reservations.get(entity_id)
            if (
                isinstance(reservation, dict)
                and reservation.get("requester_id") != requester_id
            ):
                continue
            row = dict(candidate)
            if row.get("routing_class") == "correction":
                # Warm-context routing must enforce the same durable-handoff
                # admission as the global correction queue.  Previously this
                # fast path skipped admission for every correction, so a row
                # whose reviewed component/contract scope had drifted was
                # softly reserved and advertised even though `work claim`
                # rejected it immediately.
                handoff_state = row.get("correction_review_handoff_state")
                corrected_by = row.get("correction_review_handoff_corrected_by")
                if (
                    (
                        row.get("correction_review_handoff_error")
                        and corrected_by != requester_id
                    )
                    or handoff_state == "awaiting-independent-review"
                    or (
                        handoff_state == "independently-attested"
                        and corrected_by != requester_id
                    )
                ):
                    continue
            else:
                try:
                    row["claim_admission_snapshot"] = (
                        _lean_next_claim_admission_snapshot(paths, lock, row=row)
                    )
                except (ValidationError, OSError, json.JSONDecodeError):
                    continue
            admitted.append(row)
            if len(admitted) >= limit:
                break
        if not admitted:
            return []
        if not peek:
            plan_sha256 = _lean_frozen_plan_sha256(lock)
            current_lock = load_json_stable(config.plan_lock_path)
            if (
                not isinstance(current_lock, dict)
                or _lean_frozen_plan_sha256(current_lock) != plan_sha256
            ):
                raise ValidationError(
                    "frozen Lean plan changed during context recommendation; retry"
                )
            expires = now + timedelta(seconds=reservation_seconds)
            reserved_at = now.replace(microsecond=0).isoformat()
            expires_at = expires.replace(microsecond=0).isoformat()
            for row in admitted:
                reservation = {
                    "entity_id": row["entity_id"],
                    "routing_class": row["routing_class"],
                    "work_mode": row["work_mode"],
                    "requester_id": requester_id,
                    "reserved_at": reserved_at,
                    "expires_at": expires_at,
                    "context_recommended": True,
                    "context_distance": row.get("context_distance"),
                    "context_seed_entity_id": row.get("context_seed_entity_id"),
                }
                if isinstance(row.get("claim_admission_snapshot"), dict):
                    reservation["claim_admission_snapshot"] = row[
                        "claim_admission_snapshot"
                    ]
                    reservation["plan_sha256"] = plan_sha256
                    reservation["plan_frozen_at"] = lock.get("frozen_at")
                reservations[row["entity_id"]] = reservation
                row["soft_reservation_requester_id"] = requester_id
                row["soft_reservation_seconds"] = reservation_seconds
                row["soft_reservation_expires_at"] = expires_at
            _write_lean_next_reservations(paths, reservations)
        for row in admitted:
            row.pop("claim_admission_snapshot", None)
        return admitted


def _cmd_lean_work_next(args: argparse.Namespace) -> int:
    if args.limit < 1:
        raise ValidationError("lean work next --limit must be positive")
    if args.preflight_ready and args.review_ready:
        raise ValidationError(
            "lean work next accepts only one of --preflight-ready and --review-ready"
        )
    requested_work_mode = {
        "expansion": "decomposition",
        "colonization": "kernelization",
    }.get(args.mode, args.mode)
    if args.review_ready and requested_work_mode not in {None, "review"}:
        raise ValidationError(
            "lean work next --review-ready is compatible only with --mode review"
        )
    if args.preflight_ready and requested_work_mode not in {None, "kernelization"}:
        raise ValidationError(
            "lean work next --preflight-ready is compatible only with "
            "--mode kernelization/colonization"
        )
    if not 1 <= args.reservation_seconds <= 3600:
        raise ValidationError(
            "lean work next --reservation-seconds must be between 1 and 3600"
        )
    explicit_readiness_field = (
        "review_ready"
        if args.review_ready
        else "preflight_ready"
        if args.preflight_ready
        else None
    )
    # `next` is a scheduler read, not a full graph rebuild.  It must nevertheless
    # use the lock-consistent lazy frontier rather than a generated coverage
    # snapshot: an ordinary refreeze may change the frozen root closure without
    # rewriting that snapshot, and stale rows must never be advertised as
    # CLAIM-READY.  Reservations only enlarge the bounded frontier search.
    paths = _project(args)
    requester_id = args.agent_id or os.environ.get("PROOF_ENGINE_AGENT_ID")
    if requester_id and not args.peek:
        owned = active_lean_entity_claims(paths, agent_id=requester_id)
        if owned:
            matching_owned = [
                row
                for row in owned
                if requested_work_mode is None
                or ({"expansion": "decomposition"}.get(row.get("mode"), row.get("mode")))
                == requested_work_mode
            ]
            if requested_work_mode is not None and not matching_owned:
                if args.json:
                    print(
                        json.dumps(
                            {
                                "status": "mode-blocked",
                                "requested_mode": args.mode,
                                "active_claims": [row["claim_key"] for row in owned],
                            },
                            indent=2,
                            sort_keys=True,
                        )
                    )
                else:
                    print(
                        f"MODE-BLOCKED requested={args.mode}; active-claims="
                        + ",".join(str(row["claim_key"]) for row in owned)
                        + "; finish or release existing context before switching modes"
                    )
                return 0
            owned = matching_owned
            now = datetime.now(timezone.utc)
            rows = [
                {
                    "entity_id": row["entity_id"],
                    "action_id": row.get("action_id"),
                    "claim_key": row["claim_key"],
                    "routing_class": "resume",
                    "work_mode": row["mode"],
                    "agent_id": row["agent_id"],
                    "started_at": row["started_at"],
                    "heartbeat_at": row["heartbeat_at"],
                    "expires_at": row["expires_at"],
                    "heartbeat_age_seconds": max(
                        0,
                        int(
                            (
                                now
                                - datetime.fromisoformat(row["heartbeat_at"])
                                .astimezone(timezone.utc)
                            ).total_seconds()
                        ),
                        ),
                    **_lean_work_package_fields(row, work_mode=row["mode"]),
                }
                for row in owned
            ]
            _attach_cached_gate_reuse_candidates(paths, rows)
            if args.json:
                print(json.dumps(rows, indent=2, sort_keys=True, ensure_ascii=False))
            else:
                if len(rows) > 1:
                    print(
                        f"OWNER-MULTI-CLAIM agent={requester_id} count={len(rows)}; "
                        "finish or release existing work before requesting more"
                    )
                for row in rows:
                    print(
                        f"RESUME-CLAIM {row['claim_key']} mode={row['work_mode']} "
                        f"package={row['work_package']} "
                        f"heartbeat-age={row['heartbeat_age_seconds']}s "
                        f"expires={row['expires_at']}"
                        + (
                            f" reuse-first={row['preferred_exact_reuse_entity_id']}"
                            if row.get("preferred_exact_reuse_entity_id")
                            else ""
                        )
                        + (
                            f" reuse-suggest={row['preferred_semantic_reuse_entity_id']}"
                            "(transport-required)"
                            if row.get("preferred_semantic_reuse_entity_id")
                            and not row.get("preferred_exact_reuse_entity_id")
                            else ""
                        )
                        + (
                            f" action-reuse={row['preferred_expansion_action_reuse_entity_id']}"
                            if row.get("preferred_expansion_action_reuse_entity_id")
                            else ""
                        )
                    )
            return 0
        continuation_rows = lean_owner_continuation_frontier(
            paths, agent_id=requester_id
        )
        if requested_work_mode is not None:
            continuation_rows = [
                row
                for row in continuation_rows
                if row.get("work_mode") == requested_work_mode
            ]
        if continuation_rows:
            rows = [
                {
                    **row,
                    **_lean_work_package_fields(
                        row, work_mode=str(row.get("work_mode", "kernelization"))
                    ),
                }
                for row in continuation_rows[: args.limit]
            ]
            _attach_cached_gate_reuse_candidates(paths, rows)
            if args.json:
                print(json.dumps(rows, indent=2, sort_keys=True, ensure_ascii=False))
            else:
                for row in rows:
                    print(
                        f"CONTEXT-CONTINUATION {row['entity_id']} "
                        f"mode={row['work_mode']} "
                        f"package={row['work_package']} "
                        f"parent={row.get('context_parent_entity_id')}; "
                        "same warm owner continues the subtree"
                        + (
                            f" reuse-first={row['preferred_exact_reuse_entity_id']}"
                            if row.get("preferred_exact_reuse_entity_id")
                            else ""
                        )
                        + (
                            f" reuse-suggest={row['preferred_semantic_reuse_entity_id']}"
                            "(transport-required)"
                            if row.get("preferred_semantic_reuse_entity_id")
                            and not row.get("preferred_exact_reuse_entity_id")
                            else ""
                        )
                        + (
                            f" action-reuse={row['preferred_expansion_action_reuse_entity_id']}"
                            if row.get("preferred_expansion_action_reuse_entity_id")
                            else ""
                        )
                        + (
                            f" window={row['kernel_corridor_window_id']}"
                            f" position={row['kernel_corridor_window_position']}/5"
                            if row.get("kernel_corridor_window_id")
                            else ""
                        )
                    )
            return 0
        # Explicit readiness requests are operational filters, not advisory
        # routing hints.  Let them reach the global lock-consistent selector;
        # otherwise a nearby context batch can hide a farther REVIEW-READY or
        # PREFLIGHT-READY row and even return work of the wrong lifecycle.
        if explicit_readiness_field is None:
            context_rows = _context_recommended_next_rows(
                paths,
                requester_id=requester_id,
                limit=args.limit,
                reservation_seconds=args.reservation_seconds,
                peek=args.peek,
                requested_work_mode=requested_work_mode,
            )
            if context_rows:
                context_rows = [
                    {
                        **row,
                        **_lean_work_package_fields(
                            row, work_mode=str(row.get("work_mode", "kernelization"))
                        ),
                    }
                    for row in context_rows
                ]
                _attach_cached_gate_reuse_candidates(paths, context_rows)
                if args.json:
                    print(
                        json.dumps(
                            context_rows, indent=2, sort_keys=True, ensure_ascii=False
                        )
                    )
                else:
                    for row in context_rows:
                        print(
                            f"CONTEXT-NEXT {row['entity_id']} mode={row['work_mode']} "
                            f"package={row['work_package']} "
                            f"distance={row['context_distance']} "
                            f"from={row['context_seed_entity_id']}"
                            + (
                                f" reuse-first={row['preferred_exact_reuse_entity_id']}"
                                if row.get("preferred_exact_reuse_entity_id")
                                else ""
                            )
                            + (
                                f" reuse-suggest={row['preferred_semantic_reuse_entity_id']}"
                                "(transport-required)"
                                if row.get("preferred_semantic_reuse_entity_id")
                                and not row.get("preferred_exact_reuse_entity_id")
                                else ""
                            )
                            + (
                                f" action-reuse={row['preferred_expansion_action_reuse_entity_id']}"
                                if row.get("preferred_expansion_action_reuse_entity_id")
                                else ""
                            )
                            + (
                                f" reserved-until={row['soft_reservation_expires_at']}"
                                if row.get("soft_reservation_expires_at")
                                else " peek=yes"
                            )
                        )
                return 0
    with registry_lock(_lean_next_reservations_lock_path(paths)):
        reservation_payload = _load_lean_next_reservations(paths)
        reservation_count = len(
            _active_lean_next_reservations(
                reservation_payload, now=datetime.now(timezone.utc)
            )
        )
    # Overfetch a small bounded batch so a live-owner or closure-drift row
    # discarded after a slow scan does not turn an otherwise useful frontier
    # into a false empty result.
    frontier_limit = max(args.limit + reservation_count, args.limit * 4, 8)
    coverage: dict[str, Any] | None = None
    lock: dict[str, Any] | None = None
    config = _load_config(paths)
    for attempt in range(2):
        # The advisory frontier is lock-free.  Never call it while holding the
        # short reservation lock: a slow scan must not serialize work-next.
        candidate = lean_work_frontier(paths, limit=frontier_limit)
        current_lock = load_json(config.plan_lock_path)
        if not isinstance(current_lock, dict):
            raise ValidationError("frozen Lean plan is unavailable for work-next")
        health = candidate.get("plan_health")
        candidate_frozen_at = (
            health.get("frozen_at") if isinstance(health, dict) else None
        )
        if candidate_frozen_at == current_lock.get("frozen_at"):
            coverage = candidate
            lock = current_lock
            break
        if attempt == 1:
            raise ValidationError(
                "frozen Lean plan changed during work-next frontier refresh; retry"
            )
    if coverage is None or lock is None:
        raise AssertionError("unreachable work-next frontier refresh state")
    # `work next` is a read-only router.  Waiting behind every writer merely to
    # recompute root reachability made parallel workers queue for a minute.
    # The optimistic frontier already verified live reachability and the
    # current lock generation; intersect it with this same lock's frozen DAG
    # without taking the global writer lock again.
    frozen_reachable = _frozen_root_reachable_entity_ids(lock)
    with registry_lock(_lean_next_reservations_lock_path(paths)):
        now = datetime.now(timezone.utc)
        payload = _load_lean_next_reservations(paths)
        reservations = _active_lean_next_reservations(payload, now=now)
        live_claimed_entity_ids = _active_authoritative_lean_claim_entity_ids(
            config, now=now
        )
        unclaimed_ids = {
            row.get("entity_id")
            for row in coverage["entities"]
            if row.get("coverage_state") == "unclaimed"
        }
        reservations = {
            entity_id: row
            for entity_id, row in reservations.items()
            if entity_id in unclaimed_ids
        }
        # A soft ticket is a convenience, not ownership.  Re-running `next`
        # refreshes this requester's unclaimed tickets against the current
        # frozen plan, but preserves provisional claims and all other owners.
        reservations = _drop_requester_soft_lean_next_reservations(
            reservations, requester_id=requester_id
        )
        context_owner_excluded = _context_owner_excluded_entity_ids(
            coverage, requester_id=requester_id
        )
        rows = _select_lean_work_next_rows(
            coverage,
            limit=frontier_limit,
            requester_id=requester_id,
            explicit_readiness_field=explicit_readiness_field,
            requested_work_mode=requested_work_mode,
            excluded_entity_ids=(
                set(reservations)
                | live_claimed_entity_ids
                | context_owner_excluded
            ),
            frozen_root_reachable_entity_ids=frozen_reachable,
        )
        admitted_rows: list[dict[str, Any]] = []
        for row in rows:
            routing_class = row.get("routing_class")
            if routing_class == "correction":
                admitted_rows.append(row)
                continue
            try:
                admission_snapshot = _lean_next_claim_admission_snapshot(
                    paths,
                    lock,
                    row=row,
                )
            except (ValidationError, OSError, json.JSONDecodeError):
                continue
            admitted_rows.append(
                {**row, "claim_admission_snapshot": admission_snapshot}
            )
        rows = admitted_rows[: args.limit]
        if not args.peek:
            ticketed_rows = [
                row
                for row in rows
                if isinstance(row.get("claim_admission_snapshot"), dict)
            ]
            reservation_plan_sha256: str | None = None
            if ticketed_rows:
                reservation_plan_sha256 = _lean_frozen_plan_sha256(lock)
                reservation_lock = load_json_stable(config.plan_lock_path)
                if not isinstance(reservation_lock, dict):
                    raise ValidationError(
                        "frozen Lean plan is unavailable for work-next reservation"
                    )
                if (
                    _lean_frozen_plan_sha256(reservation_lock)
                    != reservation_plan_sha256
                ):
                    raise ValidationError(
                        "frozen Lean plan changed during work-next reservation issue; retry"
                    )
            requester_id = (
                args.agent_id
                or os.environ.get("PROOF_ENGINE_AGENT_ID")
                or f"anonymous-pid-{os.getpid()}"
            )
            expires_at = now + timedelta(seconds=args.reservation_seconds)
            reserved_at_text = now.replace(microsecond=0).isoformat()
            expires_at_text = expires_at.replace(microsecond=0).isoformat()
            for row in rows:
                entity_id = row["entity_id"]
                reservation = {
                    "entity_id": entity_id,
                    "routing_class": row["routing_class"],
                    "work_mode": row["work_mode"],
                    "requester_id": requester_id,
                    "reserved_at": reserved_at_text,
                    "expires_at": expires_at_text,
                    **(
                        {"correction_review_handoff_ready": True}
                        if row.get("correction_review_handoff_ready") is True
                        else {}
                    ),
                }
                if isinstance(row.get("claim_admission_snapshot"), dict):
                    reservation["claim_admission_snapshot"] = row[
                        "claim_admission_snapshot"
                    ]
                    reservation["plan_sha256"] = reservation_plan_sha256
                    reservation["plan_frozen_at"] = lock.get("frozen_at")
                reservations[entity_id] = reservation
                row.update(
                    {
                        "soft_reservation_requester_id": requester_id,
                        "soft_reservation_seconds": args.reservation_seconds,
                        "soft_reservation_expires_at": expires_at_text,
                    }
                )
            _write_lean_next_reservations(paths, reservations)
        for row in rows:
            row.pop("claim_admission_snapshot", None)
    _attach_cached_gate_reuse_candidates(paths, rows)
    if args.json:
        print(json.dumps(rows, indent=2, sort_keys=True, ensure_ascii=False))
    else:
        explicit_label = (
            "REVIEW-READY"
            if explicit_readiness_field == "review_ready"
            else "CLAIM-READY"
            if explicit_readiness_field == "preflight_ready"
            else None
        )
        labels = {
            "correction": "URGENT-CORRECTION",
            "preflight": "PREFLIGHT-READY",
            "kernelization": "CLAIM-READY",
            "decomposition": "DECOMPOSITION-READY",
            "review": "REVIEW-READY",
        }
        dirty_unclaimed_count = len(coverage["unclaimed_dirty_entity_ids"])
        dirty_unregistered_count = len(coverage["unregistered_dirty_gate_paths"])
        if dirty_unclaimed_count or dirty_unregistered_count:
            print(
                "SCHEDULER-DIAGNOSTICS "
                f"dirty-unclaimed={dirty_unclaimed_count} "
                f"dirty-unregistered={dirty_unregistered_count}; "
                "use `lean work list` for details"
            )
        for row in rows:
            label = explicit_label or labels[row["routing_class"]]
            rebase = (
                " rebase-live-contract=required"
                if row.get("claim_rebase_required")
                else ""
            )
            print(
                f"{label} {row['entity_id']} mode={row['work_mode']} "
                f"package={row.get('work_package', '-')} "
                f"phase={row['lifecycle_phase']} "
                f"preflight={row['preflight_state']}{rebase}"
                + (
                    f" review-bundle={row['review_bundle_id']}"
                    f"[{row['review_bundle_node_count']}]"
                    if row.get("routing_class") == "review"
                    and row.get("review_bundle_id")
                    else ""
                )
                + (
                    " review=inline-before-preflight"
                    if row.get("review_inline_kernelization") is True
                    else ""
                )
                + (
                    f" reuse-first={row['preferred_exact_reuse_entity_id']}"
                    if row.get("preferred_exact_reuse_entity_id")
                    else ""
                )
                + (
                    f" reuse-suggest={row['preferred_semantic_reuse_entity_id']}"
                    "(transport-required)"
                    if row.get("preferred_semantic_reuse_entity_id")
                    and not row.get("preferred_exact_reuse_entity_id")
                    else ""
                )
                + (
                    f" action-reuse={row['preferred_expansion_action_reuse_entity_id']}"
                    if row.get("preferred_expansion_action_reuse_entity_id")
                    else ""
                )
                + (
                    f" reserved-until={row['soft_reservation_expires_at']}"
                    if row.get("soft_reservation_expires_at")
                    else " peek=yes"
                    if args.peek
                    else ""
                )
                + (
                    f" corridor-end={row['root_chain_endpoint_entity_id']}"
                    f"@{row['root_chain_endpoint_distance']}"
                    f" unlock={row['root_chain_unlock_length']}"
                    if row.get("root_chain_endpoint_entity_id")
                    else ""
                )
                + (
                    f" window={row['kernel_corridor_window_id']}"
                    f"[{row['kernel_corridor_window_size']}/"
                    f"{row['kernel_corridor_window_max_nodes']}]"
                    + (
                        f" next-window={row['kernel_corridor_continuation_entity_id']}"
                        if row.get("kernel_corridor_continuation_entity_id")
                        else ""
                    )
                    if row.get("routing_class") == "kernelization"
                    and row.get("kernel_corridor_window_id")
                    else ""
                )
                + f" -> {row['manifest']}"
            )
        if not rows:
            print(f"{explicit_label or 'WORK-READY'} none")
    return 0


def _cmd_lean_work_coverage(args: argparse.Namespace) -> int:
    paths = _project(args)
    coverage = lean_work_coverage(paths)
    # Full coverage already walks the complete manifest set.  Refresh the
    # deterministic metadata proposal cache in the same background pass,
    # never on focused claim/build/verify paths.
    _lean_metadata_plumbing_proposals(paths)
    build_lean_gate_reuse_index(paths, write=True)
    if args.json:
        print(json.dumps(coverage, indent=2, sort_keys=True, ensure_ascii=False))
        return 0
    summary = coverage["summary"]
    print(
        "Lean work coverage: "
        f"direct={summary['direct_claimed_entity_count']}, "
        f"inherited={summary['decomposition_covered_entity_count']}, "
        f"partial={summary['partially_claimed_entity_count']}, "
        f"effective={summary['effectively_claimed_entity_count']}, "
        f"unclaimed={summary['unclaimed_work_entity_count']}, "
        f"unclaimed_root={summary['unclaimed_root_work_entity_count']}, "
        f"urgent_corrections={summary['unclaimed_root_needs_correction_entity_count']}, "
        f"conflicts={summary['ownership_conflict_entity_count']}, "
        f"invalid_claims={summary['invalid_claim_count']}, "
        f"tool_diagnostics={summary['operational_diagnostic_count']}"
    )
    for row in sorted(
        coverage["entities"],
        key=lambda item: (
            item["state"] != "needs-correction",
            item["entity_id"],
        ),
    ):
        if args.root_only and not row["root_reachable"]:
            continue
        if row["coverage_state"] == "complete" and not args.all:
            continue
        print(
            f"{row['coverage_state'].upper()} {row['entity_id']} "
            f"root={'yes' if row['root_reachable'] else 'no'} "
            f"phase={row['lifecycle_phase']} "
            f"dirty={row['dirty_ownership_state']} "
            f"agents={','.join(row['effective_agent_ids']) or '-'} "
            f"unclaimed_actions={','.join(row['unclaimed_action_ids']) or '-'}"
        )
    for row in coverage["invalid_claims"]:
        print(f"INVALID {row['claim_key']}: {row['reason']}")
    for path in coverage["unregistered_dirty_gate_paths"]:
        print(f"DIRTY-UNREGISTERED {path}")
    for diagnostic in coverage["operational_diagnostics"]:
        print(f"DIAGNOSTIC {diagnostic}")
    return 2 if (
        summary["ownership_conflict_entity_count"]
        or summary["invalid_claim_count"]
    ) else 0


def _cmd_lean_work_drift(args: argparse.Namespace) -> int:
    report = inspect_lean_claim_drift(
        _project(args),
        entity_id=args.entity,
        action_id=args.action,
        agent_id=_lean_agent_id(args),
    )
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True, ensure_ascii=False))
    else:
        print(
            f"{report['classification'].upper()} {report['claim_key']} "
            f"scope={report['scope_snapshot']['scope_sha256']}"
        )
        if report["compatible_refreeze"]:
            print("AMBIENT: plan was refrozen, but this claim closure is unchanged")
        for path in report["ambient_manifest_changes"]:
            print(f"AMBIENT manifest: {path}")
        for component_id in report["ambient_component_changes"]:
            print(f"AMBIENT component: {component_id}")
        for message in report["true_drift"]:
            print(f"TRUE-DRIFT: {message}")
    return 2 if report["classification"] == "true-drift" else 0


def _cmd_lean_contract_flag(args: argparse.Namespace) -> int:
    adopt_agent_id = args.agent_id
    row = flag_lean_contract_error(
        _project(args),
        entity_id=args.entity,
        error_id=args.error_id,
        finding=args.finding,
        required_correction=args.required_correction,
        evidence=args.evidence,
        reviewer_id=args.reviewer_id,
        error_kind=args.kind,
        adopt_agent_id=adopt_agent_id,
        lease_minutes=args.lease_minutes,
    )
    owner = row.get("owner") or "UNCLAIMED"
    print(
        f"flagged {row['error_id']}: entity={row['entity_id']}, "
        f"state=needs-correction, fingerprint={row['fingerprint']}, owner={owner}"
    )
    if row.get("coverage_refresh_warning"):
        print(f"WARN: generated coverage refresh deferred: {row['coverage_refresh_warning']}")
    return 0


def _cmd_lean_work_lock_status(args: argparse.Namespace) -> int:
    """Report live lock holders and recent slow critical sections lock-free."""

    if args.recent < 0 or args.recent > 1000:
        raise ValidationError("--recent must be between 0 and 1000")
    paths = _project(args)
    candidates = [
        paths.lock,
        _lean_next_reservations_lock_path(paths),
        paths.engine_dir / "cache" / "lean-coverage-background.lock.json",
        paths.engine_dir / "build-resource.lock.json",
    ]
    candidates.extend(sorted((paths.engine_dir / "cache").glob("*.lock.json")))
    candidates = list(dict.fromkeys(candidates))
    reverify_root = paths.engine_dir / "cache" / "lean-reverify-locks"
    if reverify_root.is_dir():
        candidates.extend(sorted(reverify_root.glob("*.lock.json")))
    active: list[dict[str, Any]] = []
    now_epoch = time.time()
    for path in candidates:
        if not path.is_file():
            continue
        try:
            row = load_json_stable(path)
        except (ValidationError, OSError, json.JSONDecodeError) as exc:
            active.append(
                {
                    "path": project_relative(paths.root, path),
                    "read_error": str(exc),
                }
            )
            continue
        created_epoch = row.get("created_epoch") if isinstance(row, dict) else None
        active.append(
            {
                "path": project_relative(paths.root, path),
                "pid": row.get("pid") if isinstance(row, dict) else None,
                "host": row.get("host") if isinstance(row, dict) else None,
                "age_seconds": (
                    round(max(0.0, now_epoch - float(created_epoch)), 6)
                    if isinstance(created_epoch, (int, float))
                    else None
                ),
            }
        )
    queue_tickets = sorted(paths.engine_dir.glob("registry.lock.json.queue-*"))
    events: list[dict[str, Any]] = []
    event_root = paths.engine_dir / "cache" / "lock-events"
    if event_root.is_dir():
        for event_path in sorted(
            event_root.glob("*.json"),
            key=lambda item: item.stat().st_mtime_ns,
            reverse=True,
        )[: args.recent]:
            try:
                row = load_json_stable(event_path)
            except (ValidationError, OSError, json.JSONDecodeError):
                continue
            if isinstance(row, dict):
                events.append(row)
    payload = {
        "schema_version": 1,
        "generated_at": utc_now(),
        "lock_policy": {
            "agent_owned_source_edits": "lock-free; ownership is enforced by claim scope",
            "advisory_reads_and_generated_views": "lock-free with hash/CAS revalidation",
            "focused_preflight_build_and_check": "lock-free; selected claim closure is hash pinned",
            "global_registry_lock": (
                "short authoritative publication only: topology/components or "
                "cross-file lifecycle state"
            ),
            "domain_locks": (
                "next reservations, background refresh, "
                "preflight/check caches, and per-entity reverification"
            ),
            "lean_build_resources": (
                "independent concurrent roots; every formalization process "
                "must explicitly use -M16384"
            ),
        },
        "active_locks": active,
        "registry_queue_count": len(queue_tickets),
        "registry_queue_paths": [
            project_relative(paths.root, path) for path in queue_tickets
        ],
        "recent_slow_lock_events": events,
    }
    if args.json:
        print(json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False))
        return 0
    print(
        f"LOCK-STATUS active={len(active)} queued={len(queue_tickets)} "
        f"slow-events={len(events)}"
    )
    for row in active:
        print(
            f"ACTIVE {row['path']} pid={row.get('pid')} "
            f"age={row.get('age_seconds')}"
        )
    for row in events:
        command = " ".join(str(value) for value in row.get("command", []))
        print(
            f"SLOW lock={row.get('lock')} wait={row.get('waited_seconds')} "
            f"hold={row.get('held_seconds')} pid={row.get('pid')} {command}"
        )
    return 0


def _cmd_lean_contract_list(args: argparse.Namespace) -> int:
    rows = list_lean_contract_errors(_project(args))
    if args.json:
        print(json.dumps(rows, indent=2, sort_keys=True, ensure_ascii=False))
    else:
        for row in rows:
            owner = row.get("owner") or "UNCLAIMED"
            print(
                f"{row['status'].upper()} {row['error_id']} entity={row['entity_id']} "
                f"owner={owner} fingerprint={row['fingerprint']}"
            )
    return 0


def _cmd_lean_contract_resolve(args: argparse.Namespace) -> int:
    paths = _project(args)
    agent_id = _lean_agent_id(args)
    reviewer_id = args.reviewer_id or agent_id
    review_evidence = args.review_evidence
    if review_evidence is None:
        matching_errors = [
            row
            for row in list_lean_contract_errors(paths)
            if row.get("error_id") == args.error_id
            and row.get("entity_id") == args.entity
            and row.get("status") == "active"
        ]
        if len(matching_errors) != 1 or not isinstance(
            matching_errors[0].get("manifest"), str
        ):
            raise ValidationError(
                "cannot derive integrated correction evidence from the exact live manifest"
            )
        review_evidence = matching_errors[0]["manifest"]
    # Reconcile the corrected bytes while the correction claim and error are
    # still active.  Resolution can then atomically restore the same owner's
    # prior review/kernelization claim against the current scoped contract.
    if args.resolution != "retired":
        upgraded = upgrade_legacy_lean_plan_for_claims(
            paths,
            [args.entity],
            planning_entity_ids=(
                [args.entity]
                if args.resolution == "reclassified-expansion"
                else None
            ),
        )
        blockers = upgraded.get("explicit_claim_scope_blockers", {})
        blocker = blockers.get(args.entity) if isinstance(blockers, dict) else None
        if blocker:
            raise ValidationError(
                f"corrected contract scoped reconcile failed before resolution: {blocker}"
            )
    row = resolve_lean_contract_error(
        paths,
        entity_id=args.entity,
        error_id=args.error_id,
        agent_id=agent_id,
        reviewer_id=reviewer_id,
        resolution=args.resolution,
        review_evidence_path=review_evidence,
        review_evidence_sha256=args.review_evidence_sha256,
        runtime_defect_id=args.runtime_defect_id,
        runtime_fix_evidence=args.runtime_fix_evidence,
        decomposition_entity_prefixes=args.entity_prefix,
        decomposition_folder_prefixes=args.folder_prefix,
    )
    print(
        f"resolved {row['error_id']}: entity={row['entity_id']}, "
        f"resolution={row['resolution']}, reviewer={row['independent_reviewer_id']}"
    )
    if row.get("resumed_claim_mode"):
        print(
            f"OWNER-RESUMED {row['entity_id']} agent={row['resolved_by']} "
            f"mode={row['resumed_claim_mode']}"
        )
    if row.get("coverage_refresh_warning"):
        print(f"WARN: generated coverage refresh deferred: {row['coverage_refresh_warning']}")
    if row["resolution"] != "retired":
        print(f"reconciled corrected contract into scoped plan: {args.entity}")
    return 0


def _cmd_lean_contract_retire_set(args: argparse.Namespace) -> int:
    result = retire_lean_contract_error_set(
        _project(args),
        anchor_entity_id=args.anchor_entity,
        error_id=args.error_id,
        agent_id=_lean_agent_id(args),
        reviewer_id=args.reviewer_id,
        review_evidence_path=args.review_evidence,
        review_evidence_sha256=args.review_evidence_sha256,
        transaction_evidence_path=args.transaction_evidence,
        transaction_evidence_sha256=args.transaction_evidence_sha256,
        entity_ids=args.entity,
        entity_prefix=args.entity_prefix,
        folder_prefix=args.folder_prefix,
        surviving_entity_id=args.surviving_entity,
        surviving_manifest_sha256=args.surviving_manifest_sha256,
    )
    print(
        "CONFINED-RETIREMENT "
        f"anchor={result['anchor_entity_id']} "
        f"retired={','.join(result['retired_entity_ids'])} "
        f"commit={result['git_milestone']['commit']}"
    )
    return 0


def _cmd_lean_contract_propose_proof_closure(args: argparse.Namespace) -> int:
    paths = _project(args)
    proposal = propose_lean_proof_closure(
        paths,
        entity_id=args.entity,
        agent_id=_lean_agent_id(args),
    )
    output = (
        resolve_inside(paths.root, args.output)
        if args.output
        else paths.engine_dir
        / "generated"
        / "proof-closure-proposals"
        / f"{args.entity}.json"
    )
    atomic_write_batch({output: canonical_bytes(proposal)})
    relative = project_relative(paths.root, output).replace("\\", "/")
    if args.json:
        print(json.dumps(proposal, indent=2, sort_keys=True, ensure_ascii=False))
    else:
        print(
            f"proof-only closure proposal: {args.entity}, "
            f"candidates={proposal['unplanned_external_dependency_count']}, "
            f"output={relative}"
        )
        for candidate in proposal["candidates"]:
            producers = ",".join(
                row["entity_id"]
                for row in candidate["existing_evidence"]["producer_entities"]
            ) or "-"
            steps = ",".join(candidate["recipe_step_candidates"]) or "REVIEW"
            print(
                f"CANDIDATE {candidate['declaration']} "
                f"components={','.join(candidate['signature_component_ids']) or '-'} "
                f"existing_producers={producers} steps={steps}"
            )
    return 0


def _cmd_lean_evidence_candidates(args: argparse.Namespace) -> int:
    paths = _project(args)
    config = _load_config(paths)
    if not config.generated_json.is_file():
        raise ValidationError(
            "Lean evidence index is absent; run a plan freeze, attest, or focused preflight"
        )
    payload = load_json(config.generated_json)
    entities = payload.get("semantic_entities", []) if isinstance(payload, dict) else []
    entity = next(
        (
            row
            for row in entities
            if isinstance(row, dict) and row.get("entity_id") == args.entity
        ),
        None,
    )
    if not isinstance(entity, dict):
        raise ValidationError(
            f"Lean evidence index has no entity {args.entity}; refresh the scoped graph"
        )
    manifest = resolve_inside(paths.root, entity["manifest"], must_exist=True)
    if sha256_file(manifest) != entity.get("manifest_sha256"):
        raise ValidationError(
            "Lean evidence index is stale for the selected manifest; refresh the scoped graph"
        )
    parse_payload = load_json(config.parse_cache_path)
    parse_sources = (
        parse_payload.get("sources") if isinstance(parse_payload, dict) else None
    )
    if not isinstance(parse_sources, dict):
        raise ValidationError("Lean parse cache is unavailable for evidence freshness")
    candidates = entity.get("existing_evidence_candidates", [])
    if not isinstance(candidates, list):
        raise ValidationError("Lean evidence candidate index is malformed")
    for candidate in candidates:
        if not isinstance(candidate, dict) or not isinstance(
            candidate.get("path"), str
        ):
            raise ValidationError("Lean evidence candidate row is malformed")
        cached = parse_sources.get(candidate["path"])
        if not isinstance(cached, dict) or not isinstance(cached.get("sha256"), str):
            raise ValidationError(
                f"Lean evidence candidate source left the parse cache: {candidate['path']}"
            )
        source = resolve_inside(paths.root, candidate["path"], must_exist=True)
        if sha256_file(source) != cached["sha256"]:
            raise ValidationError(
                f"Lean evidence candidate source drifted: {candidate['path']}"
            )
    result = {
        "schema_version": 1,
        "entity_id": args.entity,
        "manifest_sha256": entity["manifest_sha256"],
        "candidate_count": len(candidates),
        "candidates": candidates,
        "advisory_only": True,
    }
    if args.json:
        print(json.dumps(result, indent=2, sort_keys=True, ensure_ascii=False))
    else:
        print(
            f"indexed Lean evidence candidates: {args.entity}, count={len(candidates)}"
        )
        for candidate in candidates:
            producer = candidate.get("producer_entity_id") or "sealed-library"
            print(
                f"CANDIDATE {candidate['declaration']} producer={producer} "
                f"components={','.join(candidate['matched_component_ids'])} "
                f"source={candidate['path']}:{candidate['line']}"
            )
    return 0


def _cmd_lean_dedup_audit(args: argparse.Namespace) -> int:
    report = audit_lean_semantic_duplicates(_project(args))
    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
        return 0
    print(
        "Lean exact semantic duplicate audit: "
        f"{report['exact_duplicate_group_count']} groups across "
        f"{report['valid_manifest_count']} valid manifests; "
        f"{report['invalid_manifest_count']} unrelated invalid manifests tolerated"
    )
    for group in report["exact_duplicate_groups"]:
        print(
            "DUPLICATE "
            f"{group['semantic_fingerprint']} canonical="
            f"{group['recommended_canonical_entity_id']}"
        )
        for row in group["entities"]:
            print(
                f"  {row['entity_id']} [{row['gate_kind']}/{row['state']}] "
                f"consumers={len(row['consumer_entity_ids'])} "
                f"claims={len(row['active_claims'])}"
            )
    return 0


def _cmd_lean_dedup_consume(args: argparse.Namespace) -> int:
    result = retire_lean_semantic_duplicate(
        _project(args),
        canonical_entity_id=args.canonical,
        duplicate_entity_id=args.duplicate,
        reviewer_id=args.reviewer_id,
        reason=args.reason,
        reviewed_definitional_equivalence=args.reviewed_definitional_equivalence,
        reviewed_equivalence_adapter=args.reviewed_equivalence_adapter,
    )
    if args.json:
        print(json.dumps(result, ensure_ascii=False, indent=2))
        return 0
    if result.get("already_retired"):
        print(
            f"ALREADY RETIRED {result['entity_id']} -> "
            f"{result['canonical_entity_id']}"
        )
        return 0
    milestone = result["git_milestone"]
    print(
        f"RETIRED DUPLICATE {result['entity_id']} -> "
        f"{result['canonical_entity_id']}; "
        f"rewired={len(result['rewired_consumer_entity_ids'])}; "
        f"interrupted_claims={len(result['interrupted_claims'])}; "
        f"milestone={milestone['commit']}"
    )
    archive = result.get("remote_archive", {})
    print(
        f"REMOTE ARCHIVE {archive.get('ref')} commit={archive.get('commit')}; "
        f"local-copy-deleted={result.get('local_archived_copy_deleted', False)}"
    )
    print(f"AGENT NOTICE {result['retirement_marker']}")
    return 0


def _cmd_lean_dedup_reconcile_retired(args: argparse.Namespace) -> int:
    result = reconcile_retired_lean_entities(
        _project(args),
        reviewer_id=args.reviewer_id,
        entity_ids=args.entity or None,
    )
    if args.json:
        print(json.dumps(result, ensure_ascii=False, indent=2))
        return 0
    print(
        "Lean retired-route reconciliation: "
        f"{len(result['changed_consumer_entity_ids'])} manifests and "
        f"{result['changed_workcard_count']} workcards updated"
    )
    if result.get("git_milestone"):
        print(f"Git milestone: {result['git_milestone']['commit']}")
    return 0


def _cmd_lean_dedup_consume_orphan(args: argparse.Namespace) -> int:
    result = retire_manifestless_lean_duplicate(
        _project(args),
        canonical_entity_id=args.canonical,
        duplicate_entity_id=args.duplicate,
        duplicate_folder=args.folder,
        reviewer_id=args.reviewer_id,
        reason=args.reason,
    )
    if args.json:
        print(json.dumps(result, ensure_ascii=False, indent=2))
        return 0
    if result.get("already_retired"):
        print(f"ALREADY RETIRED {result['entity_id']} -> {result['canonical_entity_id']}")
    else:
        print(
            f"RETIRED MANIFESTLESS DUPLICATE {result['entity_id']} -> "
            f"{result['canonical_entity_id']}; milestone={result['git_milestone']['commit']}"
        )
    return 0


def _cmd_lean_reuse_audit(args: argparse.Namespace) -> int:
    paths = _project(args)
    payload = build_lean_gate_reuse_index(paths, write=True)
    groups = payload["groups"]
    if args.entity:
        groups = [
            group
            for group in groups
            if args.entity in group.get("entity_ids", [])
        ]
    result = {**payload, "groups": groups}
    registered: list[dict[str, str]] = []
    blocked_corrections: list[dict[str, str]] = []
    if args.register_corrections:
        evidence_path = project_relative(
            paths.root, paths.generated_dir / "lean-gate-reuse-index.json"
        ).replace("\\", "/")
        correction_targets: set[str] = set()
        for group in groups:
            if group["classification"] == "direct-wrapper-duplicate":
                correction_targets.update(
                    edge["consumer"]
                    for edge in group["direct_duplicate_edges"]
                )
            elif group["classification"] == "kernel-producer-available":
                correction_targets.update(
                    entity_id
                    for entity_id in group["entity_ids"]
                    if entity_id not in group["kernel_only_entity_ids"]
                )
            else:
                correction_targets.update(group["entity_ids"])
        if correction_targets:
            upgraded = upgrade_legacy_lean_plan_for_claims(
                paths, sorted(correction_targets), refresh_coverage=False
            )
            blockers = upgraded.get("explicit_claim_scope_blockers", {})
            blocked_targets = {
                entity_id: blockers[entity_id]
                for entity_id in correction_targets
                if isinstance(blockers, dict) and entity_id in blockers
            }
            blocked_corrections.extend(
                {"entity_id": entity_id, "blocker": str(blocker)}
                for entity_id, blocker in sorted(blocked_targets.items())
            )
        config = _load_config(paths)
        statuses = load_json(config.entity_status_path).get("entities", {})
        for group in groups:
            classification = group["classification"]
            canonical = group["canonical_candidate_entity_id"]
            if classification == "direct-wrapper-duplicate":
                targets = sorted(
                    {
                        edge["consumer"]
                        for edge in group["direct_duplicate_edges"]
                    }
                )
            elif classification == "kernel-producer-available":
                targets = [
                    entity_id
                    for entity_id in group["entity_ids"]
                    if entity_id not in group["kernel_only_entity_ids"]
                ]
            else:
                targets = list(group["entity_ids"])
            for entity_id in targets:
                if entity_id in blocked_targets:
                    continue
                if statuses.get(entity_id, {}).get("state") in {
                    "kernel-only",
                    "needs-correction",
                }:
                    continue
                digest = sha256_bytes(
                    canonical_bytes(
                        {
                            "entity_id": entity_id,
                            "signature": group["normalized_signature_sha256"],
                            "classification": classification,
                        }
                    )
                )
                error_id = "REUSE-EXACT-" + digest[:24].upper()
                if classification == "parallel-exact-target-collision":
                    correction = (
                        "Adversarially audit the copied exact Gate target. Correct the "
                        "branch-specific target if the statements should differ; otherwise "
                        f"select one canonical semantic node (current candidate {canonical}), "
                        "rewire consumers, and retire the redundant node."
                    )
                else:
                    correction = (
                        f"Reuse canonical exact Gate {canonical}: rewire every consumer and "
                        "recipe/output binding to that node, then retire this duplicate. If "
                        "the paper intended a distinct statement, correct this Gate target "
                        "instead of preserving the copied proposition."
                    )
                flag_lean_contract_error(
                    paths,
                    entity_id=entity_id,
                    error_id=error_id,
                    finding=(
                        f"Exact normalized fenced Gate target duplicates "
                        f"{', '.join(candidate for candidate in group['entity_ids'] if candidate != entity_id)} "
                        f"({classification}). Expanding or kernelizing both would duplicate "
                        "the same mathematical obligation."
                    ),
                    required_correction=correction,
                    evidence=[evidence_path],
                    reviewer_id=args.reviewer_id,
                )
                registered.append(
                    {"entity_id": entity_id, "error_id": error_id}
                )
        result["registered_corrections"] = registered
        result["blocked_corrections"] = blocked_corrections
    if args.json:
        print(json.dumps(result, indent=2, sort_keys=True, ensure_ascii=False))
        return 0
    print(
        "exact Gate reuse audit: "
        f"artifacts={payload['exact_target_artifact_count']}, "
        f"duplicate-groups={payload['exact_duplicate_group_count']}, "
        f"duplicate-entities={payload['exact_duplicate_entity_count']}, "
        f"semantic-candidate-entities={payload['semantic_candidate_entity_count']}, "
        f"existing-evidence-entities="
        f"{payload['existing_evidence_candidate_entity_count']}, "
        f"expansion-action-candidates={payload['expansion_action_candidate_count']}, "
        f"expansion-actions-already-wired={payload['expansion_fully_wired_action_count']}"
    )
    for group in groups:
        print(
            f"REUSE {group['classification']} "
            f"canonical={group['canonical_candidate_entity_id']} "
            f"members={','.join(group['entity_ids'])}"
        )
    for diagnostic in payload.get("diagnostics", []):
        print(f"DIAGNOSTIC {diagnostic}")
    for row in registered:
        print(
            f"CORRECTION {row['entity_id']} error={row['error_id']} "
            "reason=exact-target-reuse"
        )
    for row in blocked_corrections:
        print(
            f"CORRECTION-BLOCKED {row['entity_id']} blocker={row['blocker']}"
        )
    return 0


def _cmd_lean_reuse_candidates(args: argparse.Namespace) -> int:
    paths = _project(args)
    advice = cached_lean_gate_reuse_advice(paths, entity_id=args.entity)
    if not any(advice.values()) and args.refresh:
        build_lean_gate_reuse_index(paths, write=True)
        advice = cached_lean_gate_reuse_advice(paths, entity_id=args.entity)
    result = {
        "schema_version": 1,
        "entity_id": args.entity,
        "exact_candidate_count": len(advice["exact"]),
        "semantic_candidate_count": len(advice["semantic"]),
        "existing_evidence_candidate_count": len(advice["existing_evidence"]),
        "expansion_action_count": len(advice["expansion_actions"]),
        "exact_candidates": advice["exact"],
        "semantic_candidates": advice["semantic"],
        "existing_evidence_candidates": advice["existing_evidence"],
        "expansion_actions": advice["expansion_actions"],
        "automatic_merge_is_exact_only": True,
        "equivalent_nonidentical_targets_require_transport": True,
    }
    if args.json:
        print(json.dumps(result, indent=2, sort_keys=True, ensure_ascii=False))
    else:
        print(
            f"Gate reuse candidates: {args.entity}, "
            f"exact={len(advice['exact'])}, "
            f"semantic={len(advice['semantic'])}, "
            f"existing-evidence={len(advice['existing_evidence'])}, "
            f"expansion-actions={len(advice['expansion_actions'])}"
        )
        for candidate in advice["exact"]:
            print(
                f"EXACT {candidate['entity_id']} "
                f"state={candidate['state']} kind={candidate['gate_kind']} "
                f"class={candidate['classification']}"
            )
        for candidate in advice["semantic"]:
            print(
                f"SEMANTIC {candidate['entity_id']} "
                f"state={candidate['state']} score={candidate['score']} "
                f"mode={candidate['reuse_mode']} transport=REQUIRED"
            )
        for candidate in advice["existing_evidence"]:
            print(
                f"LEAN-EVIDENCE {candidate['declaration']} "
                f"producer={candidate.get('producer_entity_id') or 'sealed-library'} "
                f"score={candidate['score']} review=REQUIRED"
            )
        for action in advice["expansion_actions"]:
            print(
                f"ACTION {action['action_id']} "
                f"wired={str(action['expected_children_fully_wired']).lower()} "
                f"candidates={','.join(candidate['entity_id'] for candidate in action['candidates']) or '-'}"
            )
        if not any(advice.values()) and not args.refresh:
            print("HINT run `lean reuse audit` to refresh the background index")
    return 0


def _attach_cached_gate_reuse_candidates(
    paths: ProjectPaths, rows: list[dict[str, Any]]
) -> list[dict[str, Any]]:
    for row in rows:
        entity_id = row.get("entity_id")
        if not isinstance(entity_id, str):
            continue
        advice = cached_lean_gate_reuse_advice(paths, entity_id=entity_id)
        if advice["exact"]:
            row["exact_target_reuse_candidates"] = advice["exact"][:3]
            row["preferred_exact_reuse_entity_id"] = next(
                (
                    candidate["entity_id"]
                    for candidate in advice["exact"]
                    if candidate.get("canonical_candidate") is True
                ),
                advice["exact"][0]["entity_id"],
            )
        if advice["semantic"]:
            row["semantic_reuse_candidates"] = advice["semantic"][:3]
            row["preferred_semantic_reuse_entity_id"] = advice["semantic"][0][
                "entity_id"
            ]
        if advice["existing_evidence"]:
            row["existing_evidence_candidates"] = advice[
                "existing_evidence"
            ][:3]
        if advice["expansion_actions"]:
            row["expansion_action_reuse"] = advice["expansion_actions"]
            reusable = [
                candidate
                for action in advice["expansion_actions"]
                for candidate in action.get("candidates", [])
            ]
            if reusable:
                row["preferred_expansion_action_reuse_entity_id"] = reusable[0][
                    "entity_id"
                ]
    return rows


def _cmd_lean_build(args: argparse.Namespace) -> int:
    paths = _project(args)
    policy = paths.config.get("policy", {})
    if isinstance(policy, dict) and assertion_evidence_enabled(policy):
        check_project(paths, run_checks=False)
    agent_id = _lean_agent_id(args)
    claim, report, entity, focus_paths = prepare_lean_entity_build(
        paths,
        entity_id=args.entity,
        agent_id=agent_id,
    )
    existing_check_id = existing_producer_build_check_id(entity)
    if existing_check_id is not None:
        print(
            "PASS: existing-producer semantic, dependency, and optimization "
            f"preflight; no local compiler is permitted for {args.entity}"
        )
        print(f"VERIFY-CHECK: {existing_check_id}")
        return 0
    command = list(entity["build"]["command"])
    cwd = resolve_inside(paths.root, entity["build"]["cwd"], must_exist=True)
    check_payload = load_json(paths.checks)
    check_rows = (
        check_payload.get("checks", []) if isinstance(check_payload, dict) else []
    )
    build_cwd = project_relative(paths.root, cwd).replace("\\", "/")
    matching_checks = _matching_build_formalization_checks(
        check_rows,
        command=command,
        cwd=build_cwd,
        focus_paths=focus_paths,
    )
    if len(matching_checks) > 1:
        raise ValidationError(
            "multiple formalization checks duplicate this exact build contract: "
            + ", ".join(sorted(str(row.get("id")) for row in matching_checks))
        )
    if not matching_checks:
        raise ValidationError(
            "compiler was not started: no exact formalization check matches this "
            "build contract. Register one check with the identical command/cwd and "
            "every focused source pinned; the successful run must be reusable for "
            "kernel-only promotion."
        )
    check_id = str(matching_checks[0]["id"])
    if args.preflight_only:
        print(
            f"PASS: Lean semantic plan, dependency frontier, optimization gate, "
            f"and reusable formalization check {check_id}; compiler was not "
            f"started for {args.entity}"
        )
        print(f"CWD: {cwd}")
        print("COMMAND: " + subprocess.list2cmdline(command))
        return 0
    if len(matching_checks) == 1:
        print(
            "PASS: Lean semantic plan, dependency frontier, and optimization gate; "
            f"running exact formalization check once for {args.entity}"
        )
        receipt, check_item, importable_artifact = _run_entity_formalization_check(
            paths,
            config=_load_config(paths),
            entity=entity,
            check_id=check_id,
        )
        _record_formalization_check_evidence(
            paths,
            config=_load_config(paths),
            entity=entity,
            claim=claim,
            check_id=check_id,
            check_item=check_item,
            receipt=receipt,
            importable_artifact=importable_artifact,
            focus_paths=focus_paths,
        )
        if importable_artifact is not None:
            print(
                "IMPORTABLE-ARTIFACT: "
                f"{importable_artifact['module']} -> "
                f"{importable_artifact['olean_path']}"
            )
        print(
            f"VERIFY-CACHED: {check_id}; `lean verify` will promote without "
            "restarting Lean"
        )
        return 0
    raise AssertionError("unreachable formalization-check match state")


def _matching_build_formalization_checks(
    check_rows: list[Any],
    *,
    command: list[str],
    cwd: str,
    focus_paths: set[str],
) -> list[dict[str, Any]]:
    """Find the unique registered check that can replace a duplicate build."""

    return [
        row
        for row in check_rows
        if isinstance(row, dict)
        and row.get("kind") == "formalization"
        and row.get("command") == command
        and str(row.get("cwd", ".")).replace("\\", "/").rstrip("/")
        == cwd.replace("\\", "/").rstrip("/")
        and focus_paths
        <= {
            str(item.get("path", "")).replace("\\", "/")
            for item in row.get("inputs", [])
            if isinstance(item, dict)
        }
    ]


def run_single_run_kernelization_self_check() -> None:
    command = ["powershell", "-File", "Gate/build.ps1"]
    row = {
        "id": "CHECK-GATE",
        "kind": "formalization",
        "command": command,
        "cwd": "Lean",
        "inputs": [{"path": "Lean/Gate/Entry.lean"}],
    }
    matches = _matching_build_formalization_checks(
        [row],
        command=command,
        cwd="Lean",
        focus_paths={"Lean/Gate/Entry.lean"},
    )
    if matches != [row]:
        raise ValidationError("single-run kernelization lost its exact check")
    if _matching_build_formalization_checks(
        [row],
        command=command,
        cwd="Lean",
        focus_paths={"Lean/Gate/Entry.lean", "Lean/Gate/Extra.lean"},
    ):
        raise ValidationError("single-run kernelization accepted an unpinned source")


def _cmd_lean_plan_freeze(args: argparse.Namespace) -> int:
    report = freeze_lean_plan(_project(args), args.root_entity)
    summary = report.payload["summary"]
    print(
        "frozen Lean semantic plan: "
        f"{summary['semantic_entity_count']} entities, "
        f"{summary['actionable_entity_count']} actionable gates, "
        f"{summary['expansion_entity_count']} requiring expansion"
    )
    return 0


_LEAN_MODULE_NAME = re.compile(
    r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"
)


def _lean_draft_build_contract(
    paths: ProjectPaths, *, module: str, memory: int
) -> tuple[Path, Path, list[str], dict[str, str]]:
    """Resolve the legacy focused-module build without weakening its object."""

    if _LEAN_MODULE_NAME.fullmatch(module) is None:
        raise ValidationError(f"invalid Lean module name: {module!r}")
    if isinstance(memory, bool) or not 128 <= memory <= 262144:
        raise ValidationError(
            "Lean draft-build memory must be between 128 and 262144 MiB"
        )
    lean_config_path = paths.engine_dir / "lean.json"
    lean_config = load_json(lean_config_path)
    if not isinstance(lean_config, dict) or not isinstance(
        lean_config.get("lean_root"), str
    ):
        raise ValidationError(".proof-engine/lean.json lean_root is missing")
    lean_root = resolve_inside(
        paths.root, lean_config["lean_root"], must_exist=True
    )
    if not lean_root.is_dir() or lean_root.is_symlink():
        raise ValidationError("configured Lean root must be a nonsymlink directory")
    relative_source = Path(*module.split(".")).with_suffix(".lean")
    source = resolve_inside(lean_root, relative_source, must_exist=True)
    if not source.is_file() or source.is_symlink():
        raise ValidationError(
            f"Lean draft-build module is not a nonsymlink source file: {module}"
        )
    lake = shutil.which("lake")
    if lake is None:
        raise ValidationError("Lean draft-build cannot locate lake")
    environment = dict(os.environ)
    environment[ALLOW_ENV] = "1"
    command = [
        lake,
        "env",
        "lean",
        "--trust=0",
        "-DwarningAsError=true",
        "-M",
        str(memory),
        "-q",
        str(relative_source).replace("\\", "/"),
    ]
    return lean_root, source, command, environment


def _cmd_lean_draft_build(args: argparse.Namespace) -> int:
    paths = _project(args)
    lean_root, source, command, environment = _lean_draft_build_contract(
        paths, module=args.module, memory=args.memory
    )
    probe = subprocess.run(
        [
            command[0],
            "env",
            sys.executable,
            "-c",
            (
                "import json,os; print(json.dumps({k: os.environ.get(k, '') "
                "for k in ('LEAN','LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','PATH')}))"
            ),
        ],
        cwd=lean_root,
        env=environment,
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    if probe.returncode != 0:
        detail = "\n".join(
            part.strip() for part in (probe.stdout, probe.stderr) if part.strip()
        )
        raise ValidationError(
            "Lean draft-build could not query Lake's exact compiler environment"
            + (f":\n{detail[-4000:]}" if detail else "")
        )
    try:
        lake_environment = json.loads(probe.stdout)
    except json.JSONDecodeError as exc:
        raise ValidationError(
            "Lean draft-build received malformed compiler environment JSON"
        ) from exc
    if not isinstance(lake_environment, dict) or any(
        not isinstance(lake_environment.get(key), str) or not lake_environment[key]
        for key in ("LEAN", "LEAN_PATH", "LEAN_SYSROOT", "PATH")
    ):
        raise ValidationError("Lean draft-build compiler environment is incomplete")
    lean_executable = Path(lake_environment["LEAN"]).resolve()
    lean_sysroot = Path(lake_environment["LEAN_SYSROOT"]).resolve()
    if (
        not lean_executable.is_file()
        or lean_executable.is_symlink()
        or not lean_executable.is_relative_to(lean_sysroot)
    ):
        raise ValidationError(
            "Lean draft-build compiler is not a nonsymlink file below LEAN_SYSROOT"
        )
    policy = paths.config.get("policy", {})
    artifact_policy = (
        policy.get("lean_artifact_policy", {}) if isinstance(policy, dict) else {}
    )
    allowed_external = (
        artifact_policy.get("allowed_lake_build_roots", [])
        if isinstance(artifact_policy, dict)
        else []
    )
    if not isinstance(allowed_external, list) or not all(
        isinstance(item, str) and item.strip() for item in allowed_external
    ):
        raise ValidationError(
            "policy.lean_artifact_policy.allowed_lake_build_roots must be an array of paths"
        )
    permitted_roots = [(lean_root / ".lake" / "build").resolve()]
    for raw in allowed_external:
        root = Path(raw).resolve()
        if not root.is_absolute() or not root.is_dir() or root.is_symlink():
            raise ValidationError(
                f"Lean draft-build external artifact root is invalid: {raw}"
            )
        permitted_roots.append(root)
    output_candidates: list[Path] = []
    for raw in lake_environment["LEAN_PATH"].split(os.pathsep):
        if not raw.strip():
            continue
        candidate = Path(raw).resolve()
        if tuple(part.lower() for part in candidate.parts[-2:]) != ("lib", "lean"):
            continue
        if any(
            candidate.is_relative_to(permitted_root)
            for permitted_root in permitted_roots
        ):
            output_candidates.append(candidate)
    output_candidates = sorted(set(output_candidates), key=lambda item: str(item).lower())
    if len(output_candidates) != 1:
        rendered = ", ".join(str(item) for item in output_candidates) or "none"
        raise ValidationError(
            "Lean draft-build requires one exact project Lake lib/lean output root; "
            f"found {rendered}"
        )
    output_root = output_candidates[0]
    compiler_environment = dict(environment)
    for key in ("LEAN_SRC_PATH", "LEAN_SYSROOT", "PATH"):
        if lake_environment.get(key):
            compiler_environment[key] = lake_environment[key]
    compiler_environment["LEAN_PATH"] = os.pathsep.join(
        [str(output_root), lake_environment["LEAN_PATH"]]
    )
    mapped_target: Path | None = None
    mapped_root: Path | None = None
    path_map = policy.get("lean_draft_build_path_map") if isinstance(policy, dict) else None
    if path_map is not None:
        if os.name != "nt" or not isinstance(path_map, dict):
            raise ValidationError(
                "policy.lean_draft_build_path_map requires a Windows object"
            )
        drive = path_map.get("drive")
        target = path_map.get("target", ".")
        if (
            not isinstance(drive, str)
            or re.fullmatch(r"[A-Z]:", drive) is None
            or not isinstance(target, str)
            or not target
        ):
            raise ValidationError(
                "lean_draft_build_path_map requires drive like T: and a project-relative target"
            )
        mapped_target = resolve_inside(paths.root, target, must_exist=True)
        if not mapped_target.is_dir() or mapped_target.is_symlink():
            raise ValidationError("Lean draft-build mapped target must be a nonsymlink directory")
        mapped_root = Path(drive + "\\")
        if not mapped_root.exists():
            created = subprocess.run(
                ["subst", drive, str(mapped_target)],
                stdin=subprocess.DEVNULL,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                encoding="utf-8",
                errors="replace",
                check=False,
            )
            if created.returncode != 0:
                raise ValidationError(
                    f"Lean draft-build could not establish fixed path map {drive}"
                )
        try:
            same_mapping = mapped_root.samefile(mapped_target)
        except OSError as exc:
            raise ValidationError(
                f"Lean draft-build could not validate fixed path map {drive}"
            ) from exc
        if not same_mapping:
            raise ValidationError(
                f"Lean draft-build drive {drive} is not mapped to {mapped_target}"
            )
    project_source_index: dict[str, list[Path]] | None = None

    def project_sources_for(module: str) -> list[Path]:
        nonlocal project_source_index
        if project_source_index is None:
            lean_config = load_json(paths.engine_dir / "lean.json")
            git_root_raw = (
                lean_config.get("git_root", ".")
                if isinstance(lean_config, dict)
                else "."
            )
            if not isinstance(git_root_raw, str):
                raise ValidationError(".proof-engine/lean.json git_root is invalid")
            git_root = resolve_inside(paths.root, git_root_raw, must_exist=True)
            listed = subprocess.run(
                [
                    "git",
                    "ls-files",
                    "-co",
                    "--exclude-standard",
                    "--",
                    "*.lean",
                ],
                cwd=git_root,
                stdin=subprocess.DEVNULL,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                encoding="utf-8",
                errors="replace",
                check=False,
            )
            if listed.returncode != 0:
                raise ValidationError(
                    "Lean draft-build could not enumerate project Lean sources"
                )
            project_source_index = {}
            for row in listed.stdout.splitlines():
                relative = row.strip().replace("\\", "/")
                if not relative or Path(relative).name.lower().startswith("lakefile"):
                    continue
                candidate = resolve_inside(git_root, relative)
                if not candidate.is_file() or candidate.is_symlink():
                    continue
                key = candidate.name[:-5] if candidate.name.endswith(".lean") else ""
                if key:
                    project_source_index.setdefault(key, []).append(candidate)
        suffix = Path(*module.split(".")).with_suffix(".lean")
        suffix_parts = tuple(part.lower() for part in suffix.parts)
        return sorted(
            (
                candidate
                for candidate in project_source_index.get(suffix.stem, [])
                if tuple(part.lower() for part in candidate.parts[-len(suffix_parts) :])
                == suffix_parts
            ),
            key=lambda item: str(item).lower(),
        )

    local_order: list[tuple[str, Path, Path]] = []
    local_imports: dict[str, list[str]] = {}
    visited: set[str] = set()
    active: set[str] = set()

    def visit(module: str) -> None:
        if module in visited:
            return
        if module in active:
            raise ValidationError(
                f"Lean draft-build local import cycle reaches {module}"
            )
        active.add(module)
        relative = Path(*module.split(".")).with_suffix(".lean")
        local_source = resolve_inside(lean_root, relative)
        if not local_source.exists():
            candidates = project_sources_for(module)
            if not candidates:
                active.remove(module)
                return
            if len(candidates) != 1:
                raise ValidationError(
                    f"Lean draft-build module source is ambiguous for {module}: "
                    + ", ".join(project_relative(paths.root, item) for item in candidates)
                )
            local_source = candidates[0]
        if not local_source.is_file() or local_source.is_symlink():
            raise ValidationError(
                f"Lean draft-build local import is not a nonsymlink file: {module}"
            )
        imported_modules = _imports(
            local_source.read_text(encoding="utf-8", errors="replace")
        )
        for imported in imported_modules:
            visit(imported)
        local_imports[module] = sorted(
            imported for imported in imported_modules if imported in visited
        )
        active.remove(module)
        visited.add(module)
        local_output = output_root / Path(*module.split(".")).with_suffix(".olean")
        if local_output.exists() and (
            not local_output.is_file() or local_output.is_symlink()
        ):
            raise ValidationError(
                f"Lean draft-build output is not a nonsymlink file: {local_output}"
            )
        local_order.append((module, local_source, local_output))

    visit(args.module)
    if not local_order or local_order[-1][0] != args.module:
        raise ValidationError(
            f"Lean draft-build lost the exact requested module: {args.module}"
        )
    print(
        "RESOLVED: exact focused Lean module "
        f"{args.module} at {project_relative(paths.root, source)}"
    )
    freshness_path = paths.engine_dir / "cache" / "draft-build-sources.json"
    freshness_payload: dict[str, Any] = {"schema_version": 1, "modules": {}}
    if freshness_path.is_file():
        loaded_freshness = load_json(freshness_path)
        if (
            isinstance(loaded_freshness, dict)
            and loaded_freshness.get("schema_version") == 1
            and isinstance(loaded_freshness.get("modules"), dict)
        ):
            freshness_payload = loaded_freshness
    freshness_rows = freshness_payload["modules"]
    compiler_identity = {
        "path": str(lean_executable),
        "size": lean_executable.stat().st_size,
        "mtime_ns": lean_executable.stat().st_mtime_ns,
    }
    rebuilt_modules: set[str] = set()
    for local_module, local_source, local_output in local_order:
        source_digest = sha256_file(local_source)
        output_exists = local_output.is_file()
        output_digest = sha256_file(local_output) if output_exists else None
        receipt = freshness_rows.get(local_module)
        receipt_fresh = (
            isinstance(receipt, dict)
            and receipt.get("source_path")
            == project_relative(paths.root, local_source)
            and receipt.get("source_sha256") == source_digest
            and receipt.get("output_path") == str(local_output)
            and receipt.get("output_sha256") == output_digest
            and receipt.get("compiler") == compiler_identity
            and receipt.get("local_imports") == local_imports.get(local_module, [])
        )
        legacy_mtime_fresh = (
            output_exists
            and not isinstance(receipt, dict)
            and local_source.stat().st_mtime_ns <= local_output.stat().st_mtime_ns
        )
        dependency_rebuilt = any(
            imported in rebuilt_modules
            for imported in local_imports.get(local_module, [])
        )
        must_build = (
            local_module == args.module
            or not output_exists
            or dependency_rebuilt
            or not (receipt_fresh or legacy_mtime_fresh)
        )
        if not must_build:
            continue
        local_output.parent.mkdir(parents=True, exist_ok=True)
        module_parts = local_module.split(".")
        source_root = local_source.parents[len(module_parts) - 1]
        if local_source.relative_to(source_root) != Path(*module_parts).with_suffix(
            ".lean"
        ):
            raise ValidationError(
                f"Lean draft-build source does not realize module {local_module}"
            )
        if (
            mapped_target is not None
            and mapped_root is not None
            and local_source.is_relative_to(mapped_target)
        ):
            mapped_source = mapped_root / local_source.relative_to(mapped_target)
            mapped_source_root = mapped_root / source_root.relative_to(mapped_target)
            compiler_root = str(mapped_source_root)
            compiler_source = str(mapped_source.relative_to(mapped_source_root)).replace(
                "\\", "/"
            )
            compiler_cwd = mapped_source_root
        elif os.name == "nt" and len(str(local_source)) >= 260:
            compiler_root = "\\\\?\\" + str(source_root)
            compiler_source = "\\\\?\\" + str(local_source)
            compiler_cwd = source_root
        else:
            compiler_root = str(source_root)
            compiler_source = str(local_source.relative_to(source_root)).replace(
                "\\", "/"
            )
            compiler_cwd = source_root
        local_command = [
            str(lean_executable),
            "--trust=0",
            "-DwarningAsError=true",
            "-M",
            str(args.memory),
            "-q",
            "-R",
            compiler_root,
            "-o",
            str(local_output),
            compiler_source,
        ]
        print(f"BUILD: {local_module} -> {local_output}")
        completed = subprocess.run(
            local_command,
            cwd=compiler_cwd,
            env=compiler_environment,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        stdout = completed.stdout or ""
        stderr = completed.stderr or ""
        if stdout:
            print(stdout, end="" if stdout.endswith("\n") else "\n")
        if stderr:
            print(
                stderr,
                end="" if stderr.endswith("\n") else "\n",
                file=sys.stderr,
            )
        diagnostic_error = re.search(
            r"(?m)\berror(?:\([^\r\n)]*\))?:",
            stdout + "\n" + stderr,
        )
        if completed.returncode != 0 or diagnostic_error is not None:
            return int(completed.returncode) if completed.returncode != 0 else 1
        rebuilt_modules.add(local_module)
    freshness_rows.clear()
    for local_module, local_source, local_output in local_order:
        if not local_output.is_file():
            continue
        freshness_rows[local_module] = {
            "source_path": project_relative(paths.root, local_source),
            "source_sha256": sha256_file(local_source),
            "output_path": str(local_output),
            "output_sha256": sha256_file(local_output),
            "compiler": compiler_identity,
            "local_imports": local_imports.get(local_module, []),
        }
    freshness_path.parent.mkdir(parents=True, exist_ok=True)
    atomic_write_batch({freshness_path: canonical_bytes(freshness_payload)})
    print(
        "PASS: exact focused Lean module compiled without error diagnostics "
        f"({args.module})"
    )
    return 0


def _cmd_lean_plan_upgrade_claims(args: argparse.Namespace) -> int:
    paths = _project(args)
    selected = set(args.entity or [])
    # A fail-closed correction can be blocked precisely because its own planned
    # output is the missing registry row that the correction must repair.  Let
    # only an explicitly selected, unowned entity with a live contract error use
    # the existing planning migration.  This publishes no proof evidence or
    # execution readiness; ordinary claim admission still restricts the node to
    # correction mode until the error is independently resolved.
    planning_entities = sorted(
        selected
        & {
            str(row.get("entity_id", "")).strip()
            for row in list_lean_contract_errors(paths)
            if row.get("status") == "active"
            and not str(row.get("owner") or "").strip()
        }
    )
    upgraded = upgrade_legacy_lean_plan_for_claims(
        paths,
        args.entity,
        planning_entity_ids=planning_entities,
    )
    _schedule_lean_coverage_background_refresh(
        paths, now=datetime.now(timezone.utc)
    )
    blockers = upgraded.get("explicit_claim_scope_blockers", {})
    return 2 if isinstance(blockers, dict) and blockers else 0


def _safe_decomposed_reconcile_candidates(
    paths: ProjectPaths,
    coverage: dict[str, Any],
) -> tuple[list[str], dict[str, str]]:
    """Find planning contracts that can be adopted without blessing new math.

    A new, final-root-reachable decomposed child adds an explicit obligation;
    it does not earn evidence.  Likewise, replacing a frozen expansion by an
    atomic/composite manifest is a lifecycle-only migration when the exact
    mathematical fingerprint and Gate/close declarations are unchanged.
    Everything else remains review-required and outside this batch.
    """

    config = _load_config(paths)
    lock = load_json(config.plan_lock_path)
    contracts = lock.get("entity_contracts", {})
    if not isinstance(contracts, dict):
        raise ValidationError("Lean semantic plan has no entity contracts")
    accepted: list[str] = []
    skipped: dict[str, str] = {}
    for row in coverage.get("entities", []):
        if not isinstance(row, dict):
            continue
        entity_id = row.get("entity_id")
        if not isinstance(entity_id, str) or not entity_id:
            continue
        if (
            not row.get("root_reachable")
            or row.get("coverage_state") != "unclaimed"
            or row.get("state") != "open"
            or row.get("gate_kind") == "expansion"
            or row.get("frozen_manifest_current")
        ):
            continue
        if row.get("gate_kind") in {"atomic", "composite"} and not row.get(
            "decomposition_complete"
        ):
            skipped[entity_id] = "executable manifest is not decomposition-complete"
            continue
        manifest_relative = row.get("manifest")
        if not isinstance(manifest_relative, str) or not manifest_relative:
            skipped[entity_id] = "live manifest path is missing"
            continue
        try:
            manifest = load_json(
                resolve_inside(paths.root, manifest_relative, must_exist=True)
            )
        except (ValidationError, OSError, json.JSONDecodeError) as exc:
            skipped[entity_id] = str(exc)
            continue
        frozen = contracts.get(entity_id)
        if frozen is None:
            # A new decomposed child is planning debt, never proof evidence.
            accepted.append(entity_id)
            continue
        if not isinstance(frozen, dict):
            skipped[entity_id] = "frozen entity contract is malformed"
            continue
        if frozen.get("gate_kind") != "expansion" or manifest.get(
            "gate_kind"
        ) not in {"atomic", "composite"}:
            skipped[entity_id] = "live change is not an expansion completion"
            continue
        lean_contract = manifest.get("lean_contract")
        if not isinstance(lean_contract, dict):
            skipped[entity_id] = "live manifest lacks lean_contract"
            continue
        target_checks = {
            "semantic_fingerprint": _manifest_semantic_fingerprint(manifest),
            "gate_declaration": lean_contract.get("gate_declaration"),
            "close_declaration": lean_contract.get("close_declaration"),
            "semantic_declarations": lean_contract.get(
                "semantic_declarations", []
            ),
        }
        drift = [
            field
            for field, live_value in target_checks.items()
            if frozen.get(field) != live_value
        ]
        if drift:
            skipped[entity_id] = (
                "expansion completion changed mathematical target fields: "
                + ", ".join(drift)
            )
            continue
        accepted.append(entity_id)
    return sorted(set(accepted)), dict(sorted(skipped.items()))


def _cmd_lean_plan_reconcile(args: argparse.Namespace) -> int:
    """Refresh safe metadata and adopt only explicitly reviewed contracts."""

    paths = _project(args)
    # Reconcile is selected/read-mostly.  Use the optimistic read-only
    # frontier snapshot rather than holding the global writer lock through a
    # complete thousand-node coverage render before touching one contract.
    before = lean_work_frontier(paths, limit=max(1, len(args.entity)))
    auto_candidates: list[str] = []
    auto_skipped: dict[str, str] = {}
    if args.adopt_decomposed:
        auto_candidates, auto_skipped = _safe_decomposed_reconcile_candidates(
            paths, before
        )
    selected = sorted(set(args.entity) | set(auto_candidates))
    entity_index = {row["entity_id"]: row for row in before["entities"]}
    unknown = sorted(set(selected) - set(entity_index))
    if unknown:
        raise ValidationError(
            "cannot reconcile unknown Lean gate entities: " + ", ".join(unknown)
        )
    reviewed_contracts: list[str] = []
    review_required: dict[str, str] = {}
    for entity_id in selected:
        row = entity_index[entity_id]
        # ``--accept-live-contract`` is also the explicit review boundary for
        # semantic-component registry changes in an otherwise byte-identical
        # manifest.  A component can gain a required role, or be reclassified
        # from a gate output to the exact existing Lean definition, without
        # changing the consumer's gate.json.  Skipping a manifest-current
        # selection here left the plan/claim pinned to the old component hash
        # even though the operator explicitly asked to adopt the live scoped
        # contract.  Without the flag we retain the cheap no-op path.
        if row["frozen_manifest_current"] and not args.accept_live_contract:
            continue
        if entity_id in auto_candidates:
            reviewed_contracts.append(entity_id)
            continue
        if not args.accept_live_contract:
            review_required[entity_id] = (
                "live contract differs from or is absent in the frozen plan; "
                "rerun with --accept-live-contract after reviewing the exact manifest"
            )
        else:
            reviewed_contracts.append(entity_id)

    active_claims = before.get("active_claims", [])
    live_manifest_hashes = {
        row["manifest"]: row["manifest_sha256"]
        for row in before["entities"]
    }
    config = _load_config(paths)
    try:
        current_component_hashes = _raw_semantic_component_hashes(config)
    except ValidationError:
        current_component_hashes = None
    ambient_claims: list[dict[str, Any]] = []
    ambient_rebase_claims: list[dict[str, Any]] = []
    true_drift_claims: dict[str, list[str]] = {}
    for claim in active_claims:
        try:
            drift = inspect_lean_claim_drift(
                paths,
                entity_id=claim["entity_id"],
                action_id=claim.get("action_id"),
                agent_id=claim["agent_id"],
                live_manifest_hashes=live_manifest_hashes,
                current_component_hashes=current_component_hashes,
            )
        except ValidationError as exc:
            true_drift_claims[claim["claim_key"]] = [str(exc)]
            continue
        if drift["true_drift"]:
            true_drift_claims[claim["claim_key"]] = drift["true_drift"]
        elif drift["classification"] == "ambient-drift" or drift["compatible_refreeze"]:
            ambient_claims.append(claim)
            if drift["compatible_refreeze"]:
                ambient_rebase_claims.append(claim)

    applied_claim_rebases: list[str] = []
    if args.apply:
        if reviewed_contracts:
            upgraded = upgrade_legacy_lean_plan_for_claims(
                paths,
                reviewed_contracts,
                planning_entity_ids=[
                    entity_id
                    for entity_id in reviewed_contracts
                    if entity_id in auto_candidates
                ],
            )
            blockers = upgraded.get("explicit_claim_scope_blockers", {})
            if isinstance(blockers, dict):
                for entity_id, reason in blockers.items():
                    review_required[entity_id] = str(reason)
                reviewed_contracts = [
                    entity_id
                    for entity_id in reviewed_contracts
                    if entity_id not in blockers
                ]
        for claim in ambient_rebase_claims:
            expires_at = claim.get("expires_at")
            lease_minutes = 120
            if isinstance(expires_at, str):
                try:
                    from datetime import datetime, timezone

                    expires = datetime.fromisoformat(expires_at.replace("Z", "+00:00"))
                    remaining = expires - datetime.now(timezone.utc)
                    lease_minutes = max(1, int(remaining.total_seconds() // 60) + 1)
                except ValueError:
                    pass
            try:
                heartbeat_lean_entity_claim(
                    paths,
                    entity_id=claim["entity_id"],
                    action_id=claim.get("action_id"),
                    agent_id=claim["agent_id"],
                    lease_minutes=lease_minutes,
                )
                applied_claim_rebases.append(claim["claim_key"])
            except ValidationError as exc:
                true_drift_claims[claim["claim_key"]] = [str(exc)]

    after = lean_work_coverage(paths)
    report = {
        "schema_version": 1,
        "applied": bool(args.apply),
        "generated_views_refreshed": True,
        "selected_entity_ids": selected,
        "auto_adopt_decomposed_candidate_ids": auto_candidates,
        "auto_adopt_decomposed_skipped": auto_skipped,
        "accepted_live_contract_entity_ids": reviewed_contracts if args.apply else [],
        "ambient_claim_rebase_candidates": [
            claim["claim_key"] for claim in ambient_rebase_claims
        ],
        "ambient_only_claims": [
            claim["claim_key"]
            for claim in ambient_claims
            if claim not in ambient_rebase_claims
        ],
        "ambient_claims_rebased": applied_claim_rebases,
        "true_drift_claims": true_drift_claims,
        "review_required": review_required,
        "progress": after["progress"],
        "plan_health": after["progress"]["plan"],
    }
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True, ensure_ascii=False))
    else:
        root = report["progress"]["root"]
        health = report["plan_health"]
        print(
            "Lean metadata reconcile: "
            f"applied={'yes' if args.apply else 'no'}, "
            f"root={root['kernel_only']}/{root['total']}, "
            f"remaining={root['remaining']}, "
            f"drift={'yes' if health['drifted'] else 'no'}"
        )
        print(
            "SAFE: generated progress/status views refreshed; "
            f"ambient-only claims={len(ambient_claims) - len(ambient_rebase_claims)}, "
            f"scope rebase candidates={len(ambient_rebase_claims)}, "
            f"rebased={len(applied_claim_rebases)}"
        )
        if args.adopt_decomposed:
            print(
                "DECOMPOSED-ADOPTION "
                f"candidates={len(auto_candidates)} "
                f"skipped={len(auto_skipped)}"
            )
        if review_required:
            for entity_id, reason in sorted(review_required.items()):
                print(f"REVIEW-REQUIRED {entity_id}: {reason}")
        if true_drift_claims:
            for claim_key, reasons in sorted(true_drift_claims.items()):
                print(f"TRUE-DRIFT {claim_key}: {'; '.join(reasons)}")
        reconciliation = health["reconciliation"]
        print(
            "PLAN-DEBT "
            f"new={reconciliation['new_live_contracts_require_review']} "
            f"missing={reconciliation['missing_live_contracts_require_review']} "
            f"changed={reconciliation['changed_live_contracts_require_review']} "
            f"full_refreeze_safe={'yes' if reconciliation['automatic_full_refreeze_safe'] else 'no'}"
        )
    selected_true_drift = {
        key: reasons
        for key, reasons in true_drift_claims.items()
        if key.split("#", 1)[0] in selected
    }
    return 2 if review_required or selected_true_drift else 0


def _cmd_lean_frontier(args: argparse.Namespace) -> int:
    paths = _project(args)
    if args.strict:
        report = scan_lean_graph(paths)
        write_lean_graph(paths, report)
        structural = _structural_lean_errors(report.errors)
        if structural:
            raise ValidationError(
                "Lean semantic graph failed:\n- " + "\n- ".join(structural)
            )
        for entity in report.payload["semantic_entities"]:
            if entity.get("occupied"):
                claims = ", ".join(
                    f"{row['agent_id']} since {row['started_at']} ({row['mode']})"
                    for row in entity["effective_work_claims"]
                )
                print(
                    f"OCCUPIED {entity['entity_id']} "
                    f"[{entity['ownership_coverage']}] <- {claims}"
                )
                for action_id in entity.get("unclaimed_action_ids", []):
                    print(
                        f"AVAILABLE-ACTION {entity['entity_id']}#{action_id} "
                        f"-> {entity['folder']}"
                    )
            elif entity["state"] == "needs-correction":
                print(
                    f"URGENT-CORRECTION {entity['entity_id']} -> {entity['folder']}"
                )
            elif entity["expansion_required"]:
                print(f"EXPAND {entity['entity_id']} -> {entity['folder']}")
            elif entity["actionable"]:
                print(f"READY {entity['entity_id']} -> {entity['folder']}")
            elif args.blocked and entity["state"] == "open":
                print(
                    f"BLOCKED {entity['entity_id']} <- "
                    + ", ".join(entity["blocked_by"])
                )
        return 0

    coverage = lean_work_coverage(paths)
    if args.json:
        print(json.dumps(coverage, indent=2, sort_keys=True, ensure_ascii=False))
        return 0
    health = coverage["plan_health"]
    summary = coverage["summary"]
    print(
        "Lean operational frontier: "
        f"entities={summary['manifest_entity_count']}, "
        f"claimed={summary['effectively_claimed_entity_count']}, "
        f"root_expansion={summary['root_reachable_expansion_entity_count']}, "
        f"root_expansion_unclaimed={summary['unclaimed_root_reachable_expansion_entity_count']}, "
        f"unclaimed_root={summary['unclaimed_root_work_entity_count']}, "
        f"urgent_corrections={summary['unclaimed_root_needs_correction_entity_count']}, "
        f"plan_drifted={'yes' if health['drifted'] else 'no'}"
    )
    for diagnostic in coverage["operational_diagnostics"]:
        print(f"DIAGNOSTIC {diagnostic}")
    for entity in sorted(
        coverage["entities"],
        key=lambda row: (
            row["state"] != "needs-correction",
            row["coverage_state"] not in {
                "conflict",
                "direct-claimed",
                "decomposition-covered",
                "partially-claimed",
            },
            row["entity_id"],
        ),
    ):
        if not args.all and not entity["root_reachable"]:
            continue
        target = entity["manifest"]
        if entity["state"] == "needs-correction":
            owner = ",".join(entity["effective_agent_ids"]) or "UNCLAIMED"
            print(
                f"URGENT-CORRECTION {entity['entity_id']} owner={owner} -> {target}"
            )
        elif entity["coverage_state"] == "conflict":
            print(
                f"OWNERSHIP-CONFLICT {entity['entity_id']} agents="
                f"{','.join(entity['effective_agent_ids'])} -> {target}"
            )
        elif entity["coverage_state"] in {
            "direct-claimed",
            "decomposition-covered",
            "partially-claimed",
        }:
            print(
                f"OCCUPIED {entity['entity_id']} "
                f"[{entity['coverage_state']}] agents="
                f"{','.join(entity['effective_agent_ids'])} -> {target}"
            )
            for action_id in entity["unclaimed_action_ids"]:
                print(f"AVAILABLE-ACTION {entity['entity_id']}#{action_id} -> {target}")
        elif entity["gate_kind"] == "expansion":
            print(
                f"EXPAND {entity['entity_id']} "
                f"phase={entity['decomposition_phase']} -> {target}"
            )
        elif entity["lifecycle_phase"] == "unfrozen-live":
            print(f"UNFROZEN-LIVE {entity['entity_id']} -> {target}")
        elif entity["lifecycle_phase"] == "frozen-contract-drifted":
            print(f"PLAN-DRIFT {entity['entity_id']} -> {target}")
        elif entity["lifecycle_phase"] == "kernel-evidence-drifted":
            print(f"KERNEL-EVIDENCE-DRIFT {entity['entity_id']} -> {target}")
        elif entity["preflight_ready"]:
            print(f"PREFLIGHT-READY {entity['entity_id']} -> {target}")
        elif entity["claim_ready"]:
            print(f"CLAIM-READY {entity['entity_id']} preflight=required -> {target}")
        elif args.blocked and entity["state"] == "open":
            reasons = entity.get("claim_admission_blockers") or entity["blocked_by"]
            print(
                f"BLOCKED {entity['entity_id']} <- "
                + "; ".join(reasons)
            )
    return 2 if (
        summary["ownership_conflict_entity_count"]
        or summary["invalid_claim_count"]
        or summary["operational_diagnostic_count"]
    ) else 0


def _cmd_lean_status(args: argparse.Namespace) -> int:
    coverage = _fast_lean_operational_coverage(_project(args))
    if args.json:
        print(json.dumps(coverage, indent=2, sort_keys=True, ensure_ascii=False))
        return 0
    summary = coverage["summary"]
    health = coverage["plan_health"]
    progress = coverage["progress"]["root"]
    kinds = progress["remaining_by_manifest_kind"]
    expansions = progress["expansions"]
    kernelization = progress["kernelization"]
    corrections = progress["corrections"]
    print(
        "PROGRESS "
        f"kernel_only={progress['kernel_only']}/{progress['total']} "
        f"complete={progress['completion_percent']:.2f}% "
        f"remaining={progress['remaining']} "
        f"atomic={kinds['atomic']} composite={kinds['composite']} "
        f"existing={kinds['existing-producer']} "
        f"expansion_manifest={kinds['expansion']}"
    )
    print(
        "EXPANSION_WORK "
        f"required={expansions['required']} active={expansions['active']} "
        f"unclaimed={expansions['unclaimed']} "
        f"raw_manifests={expansions['raw_expansion_manifest_count']}"
    )
    print(
        "KERNELIZATION_WORK "
        f"required={kernelization['required']} active={kernelization['active']} "
        f"unclaimed={kernelization['unclaimed']} "
        f"claimable={kernelization['claimable_now']} "
        f"waiting_for_dependencies={kernelization['waiting_for_dependencies']}"
    )
    print(
        "CORRECTION_EXCEPTION "
        f"required={corrections['required']} "
        f"active={corrections['active_entities']} "
        f"unclaimed={corrections['unclaimed_entities']}"
    )
    print(
        "OWNERSHIP "
        f"active_claims={progress['active_claim_records']} "
        f"direct_claimed_entities={progress['directly_claimed_entities']} "
        f"effectively_claimed_entities={progress['effectively_claimed_entities']}"
    )
    print(
        "TOOL_METADATA "
        f"available={'yes' if health['available'] else 'no'} "
        f"snapshot_current={'no' if health['drifted'] else 'yes'} "
        f"frozen_at={health['frozen_at'] or '-'} "
        f"engine={health['proof_engine_version'] or '-'} "
        f"new={len(health['new_live_entity_ids'])} "
        f"missing={len(health['missing_frozen_entity_ids'])} "
        f"changed={len(health['changed_frozen_entity_ids'])}"
    )
    for diagnostic in coverage["operational_diagnostics"]:
        print(f"DIAGNOSTIC {diagnostic}")
    for row in coverage["invalid_claims"]:
        print(f"INVALID-CLAIM {row['claim_key']}: {row['reason']}")
    return 2 if (
        summary["ownership_conflict_entity_count"]
        or summary["invalid_claim_count"]
        or summary["operational_diagnostic_count"]
    ) else 0


def _progress_text(coverage: dict[str, Any]) -> str:
    root = coverage["progress"]["root"]
    kinds = root["remaining_by_manifest_kind"]
    expansions = root["expansions"]
    health = coverage["plan_health"]
    metadata = coverage.get("progress", {}).get("metadata_plumbing", {})
    metadata_text = (
        f" | metadata-proposals={metadata.get('proposal_count', 0)}"
        f" safe={metadata.get('safe_metadata_only_count', 0)}"
        if isinstance(metadata, dict) and metadata
        else ""
    )
    return (
        f"{coverage['generated_at']} | "
        f"root {root['kernel_only']}/{root['total']} "
        f"({root['completion_percent']:.2f}%) remaining={root['remaining']} | "
        f"atomic={kinds['atomic']} composite={kinds['composite']} "
        f"existing={kinds['existing-producer']} expansion-manifest={kinds['expansion']} | "
        f"expansion-required={expansions['required']} active={expansions['active']} "
        f"unclaimed={expansions['unclaimed']} | "
        f"active-claims={root['active_claim_records']} "
        f"claimed-entities={root['effectively_claimed_entities']} | "
        f"corrections={root['corrections']['required']} | "
        f"kernelization={root['kernelization']['required']} "
        f"ready={root['kernelization']['claimable_now']} "
        f"waiting={root['kernelization']['waiting_for_dependencies']}"
        + metadata_text
    )


LEAN_COVERAGE_BACKGROUND_REFRESH_SECONDS = 15
LEAN_COVERAGE_BACKGROUND_COOLDOWN_SECONDS = 120


def _coverage_generated_at(payload: dict[str, Any]) -> datetime | None:
    value = payload.get("generated_at")
    if not isinstance(value, str):
        return None
    try:
        parsed = datetime.fromisoformat(value.replace("Z", "+00:00"))
    except ValueError:
        return None
    if parsed.tzinfo is None:
        return None
    return parsed.astimezone(timezone.utc)


def _schedule_lean_coverage_background_refresh(
    paths: ProjectPaths, *, now: datetime
) -> bool:
    """Start at most one periodic full-coverage refresh without blocking CLI."""

    lease_path = paths.engine_dir / "cache" / "lean-coverage-background.json"
    lease_lock = paths.engine_dir / "cache" / "lean-coverage-background.lock.json"
    with registry_lock(lease_lock):
        if lease_path.is_file():
            try:
                lease = load_json_stable(lease_path)
                started = datetime.fromisoformat(
                    str(lease.get("started_at", "")).replace("Z", "+00:00")
                ).astimezone(timezone.utc)
            except (ValidationError, ValueError, TypeError):
                started = now - timedelta(
                    seconds=LEAN_COVERAGE_BACKGROUND_COOLDOWN_SECONDS + 1
                )
            if (
                now - started
            ).total_seconds() < LEAN_COVERAGE_BACKGROUND_COOLDOWN_SECONDS:
                return False
        command = [
            sys.executable,
            str(paths.engine_dir / "proof-engine.py"),
            "--project",
            str(paths.root),
            "lean",
            "work",
            "coverage",
            "--json",
        ]
        log_path = paths.engine_dir / "cache" / "lean-coverage-background.log"
        log_path.parent.mkdir(parents=True, exist_ok=True)
        log = log_path.open("ab")
        creationflags = (
            getattr(subprocess, "CREATE_NO_WINDOW", 0) if os.name == "nt" else 0
        )
        try:
            process = subprocess.Popen(
                command,
                cwd=paths.root,
                stdin=subprocess.DEVNULL,
                # The command already persists generated coverage.  Its JSON
                # stdout is megabytes of duplicate data and must not grow an
                # unbounded background log.
                stdout=subprocess.DEVNULL,
                stderr=log,
                creationflags=creationflags,
            )
        finally:
            log.close()
        atomic_write_batch(
            {
                lease_path: canonical_bytes(
                    {
                        "schema_version": 1,
                        "pid": process.pid,
                        "started_at": now.isoformat(),
                        "command": command,
                    }
                )
            }
        )
        return True


def _fast_lean_operational_coverage(paths: ProjectPaths) -> dict[str, Any]:
    """Return meaningful cached progress and refresh the full graph off-path."""

    coverage_path = paths.generated_dir / "lean-work-coverage.json"
    cached = load_json_stable(coverage_path) if coverage_path.is_file() else None
    if not isinstance(cached, dict) or not isinstance(cached.get("progress"), dict):
        # A project with no prior generated state pays one initial synchronous
        # scan; every later status/progress call is cache-only.
        return lean_work_coverage(paths)
    # Claims are tiny and authoritative.  Overlay them on the cached graph so
    # a host recovery, claim, or release is visible immediately while the
    # expensive structural refresh continues in the background.
    live_claims = active_lean_entity_claims(paths)
    covered_entity_ids: set[str] = set()
    direct_entity_ids: set[str] = set()
    for claim in live_claims:
        entity_id = claim.get("entity_id")
        if isinstance(entity_id, str) and entity_id:
            direct_entity_ids.add(entity_id)
            covered_entity_ids.add(entity_id)
        if claim.get("mode") == "decomposition":
            scope = claim.get("scope_snapshot")
            if isinstance(scope, dict):
                covered_entity_ids.update(
                    descendant_id
                    for descendant_id in scope.get(
                        "observed_descendant_entity_ids", []
                    )
                    if isinstance(descendant_id, str) and descendant_id
                )
    cached_rows = [
        row for row in cached.get("entities", []) if isinstance(row, dict)
    ]
    root_remaining_ids = {
        row.get("entity_id")
        for row in cached_rows
        if row.get("root_reachable") is True
        and row.get("lifecycle_phase") != "kernel-only"
    }
    root_entity_ids = {
        row.get("entity_id")
        for row in cached_rows
        if row.get("root_reachable") is True
    }
    root_direct_ids = direct_entity_ids & root_remaining_ids
    root_covered_ids = covered_entity_ids & root_remaining_ids
    root_expansion_ids = {
        row.get("entity_id")
        for row in cached_rows
        if row.get("root_reachable") is True
        and row.get("lifecycle_phase") == "expansion-required"
    }
    root_correction_ids = {
        row.get("entity_id")
        for row in cached_rows
        if row.get("root_reachable") is True
        and row.get("lifecycle_phase") == "needs-correction"
    }
    root_live_claims = [
        claim for claim in live_claims if claim.get("entity_id") in root_entity_ids
    ]
    summary = cached.get("summary")
    root_progress = cached.get("progress", {}).get("root")
    if isinstance(summary, dict):
        summary["active_claim_count"] = len(live_claims)
        summary["direct_claimed_entity_count"] = len(direct_entity_ids)
        summary["effectively_claimed_entity_count"] = len(covered_entity_ids)
    if isinstance(root_progress, dict):
        root_progress["effectively_claimed_entities"] = len(root_covered_ids)
        root_progress["directly_claimed_entities"] = len(root_direct_ids)
        root_progress["active_claim_records"] = len(root_live_claims)
        expansions = root_progress.get("expansions")
        if isinstance(expansions, dict):
            expansions["required"] = len(root_expansion_ids)
            expansions["active"] = len(root_expansion_ids & root_covered_ids)
            expansions["unclaimed"] = len(root_expansion_ids - root_covered_ids)
        corrections = root_progress.get("corrections")
        if isinstance(corrections, dict):
            corrections["required"] = len(root_correction_ids)
            corrections["active_entities"] = len(root_correction_ids & root_covered_ids)
            corrections["unclaimed_entities"] = len(
                root_correction_ids - root_covered_ids
            )
            corrections["active_claim_records"] = sum(
                claim.get("mode") == "correction" for claim in root_live_claims
            )
    if isinstance(summary, dict):
        summary["root_effectively_claimed_remaining_entity_count"] = len(
            root_covered_ids
        )
        summary["claimed_root_reachable_expansion_entity_count"] = len(
            root_expansion_ids & root_covered_ids
        )
        summary["unclaimed_root_reachable_expansion_entity_count"] = len(
            root_expansion_ids - root_covered_ids
        )
        summary["unclaimed_root_needs_correction_entity_count"] = len(
            root_correction_ids - root_covered_ids
        )
    metadata_proposal_path = (
        paths.generated_dir / "lean-metadata-plumbing-proposals.json"
    )
    if metadata_proposal_path.is_file():
        try:
            metadata_proposals = load_json_stable(metadata_proposal_path)
        except ValidationError:
            metadata_proposals = None
        if isinstance(metadata_proposals, dict):
            cached["progress"]["metadata_plumbing"] = {
                "proposal_count": metadata_proposals.get("proposal_count", 0),
                "safe_metadata_only_count": metadata_proposals.get(
                    "safe_metadata_only_count", 0
                ),
                "review_required_count": metadata_proposals.get(
                    "review_required_count", 0
                ),
                "generated_at": metadata_proposals.get("generated_at"),
            }
    cached["active_claims"] = live_claims
    now = datetime.now(timezone.utc)
    generated_at = _coverage_generated_at(cached)
    age_seconds = (
        max(0.0, (now - generated_at).total_seconds())
        if generated_at is not None
        else float("inf")
    )
    refresh_started = False
    if age_seconds >= LEAN_COVERAGE_BACKGROUND_REFRESH_SECONDS:
        refresh_started = _schedule_lean_coverage_background_refresh(
            paths, now=now
        )
    return {
        **cached,
        "cache_state": {
            "source": "generated-full-coverage",
            "age_seconds": None if age_seconds == float("inf") else round(age_seconds, 3),
            "background_refresh_started": refresh_started,
            "background_refresh_threshold_seconds": (
                LEAN_COVERAGE_BACKGROUND_REFRESH_SECONDS
            ),
        },
    }


def _cmd_lean_progress(args: argparse.Namespace) -> int:
    if args.interval < 1.0:
        raise ValidationError("lean progress --interval must be at least 1 second")
    if args.watch and args.json:
        raise ValidationError("lean progress --watch cannot be combined with --json")
    paths = _project(args)
    try:
        while True:
            coverage = _fast_lean_operational_coverage(paths)
            if args.json:
                print(
                    json.dumps(
                        {
                            "generated_at": coverage["generated_at"],
                            "progress": coverage["progress"],
                        },
                        indent=2,
                        sort_keys=True,
                        ensure_ascii=False,
                    )
                )
            else:
                if args.watch and sys.stdout.isatty():
                    print("\033[2J\033[H", end="")
                print(_progress_text(coverage), flush=True)
            if not args.watch:
                return 0
            time.sleep(args.interval)
    except KeyboardInterrupt:
        return 0


def _cmd_lean_verify(args: argparse.Namespace) -> int:
    agent_id = _lean_agent_id(args)
    paths = _project(args)
    report = promote_lean_entity_kernel_only(
        paths,
        args.entity,
        args.check,
        agent_id,
        promote_only=args.promote_only,
        reverify=args.reverify,
    )
    entity = next(
        item
        for item in report.payload["semantic_entities"]
        if item["entity_id"] == args.entity
    )
    print(f"kernel-only entity verified: {args.entity}")
    print(f"assurance: {entity['assurance']['label']}")
    print("automated dependency-ready frontier: refresh with `lean work next`")
    print(f"PASS: {entity['planned_close_declaration']}")
    return 0


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="proof-engine")
    parser.add_argument("--project", type=Path, help="project root (auto-discovered by default)")
    sub = parser.add_subparsers(dest="command", required=True)

    from .install_cli import add_arguments, run_install
    install = sub.add_parser("install", help="initialize or update a project's managed runtime")
    add_arguments(install)
    install.set_defaults(func=run_install)

    version = sub.add_parser("version")
    version.set_defaults(func=lambda args: (print(__version__) or 0))

    check = sub.add_parser("check")
    check.add_argument(
        "--run",
        action="store_true",
        help="execute changed checks and reuse identical successful receipts",
    )
    check.add_argument(
        "--fresh",
        action="store_true",
        help="with --run, require one fresh single-flight execution per check",
    )
    check.add_argument(
        "--jobs",
        type=int,
        default=None,
        help="local workers bounded by policy.max_parallel_registered_checks",
    )
    check.set_defaults(func=_cmd_check)

    status = sub.add_parser("status")
    status.add_argument("--json", action="store_true")
    status.set_defaults(func=_cmd_status)
    render = sub.add_parser("render")
    render.set_defaults(func=_cmd_render)
    update = sub.add_parser("update")
    update.add_argument("--ref", help="exact tag or branch; defaults to latest release")
    update.set_defaults(func=_cmd_update)
    build = sub.add_parser("build", help="run the engine, documentation, and project build gates")
    build.add_argument(
        "--fresh",
        action="store_true",
        help="require one fresh single-flight execution per registered check",
    )
    build.add_argument(
        "--jobs",
        type=int,
        default=None,
        help="local workers bounded by policy.max_parallel_registered_checks",
    )
    build.set_defaults(func=_cmd_build)

    lean = sub.add_parser(
        "lean",
        help="graph Lean modules, declarations, gates, and main-chain consumers",
    )
    lean_sub = lean.add_subparsers(dest="lean_command", required=True)
    lean_init = lean_sub.add_parser("init")
    lean_init.add_argument("--lean-root", required=True)
    lean_init.add_argument(
        "--git-root",
        default=".",
        help="project-relative Git root containing the Lean tree",
    )
    lean_init.add_argument("--include", action="append", required=True)
    lean_init.add_argument("--root-module", action="append", required=True)
    lean_init.add_argument(
        "--gate-name-regex",
        default=r"(?:Gate|ProgressGate|Input|Output)$",
    )
    lean_init.add_argument("--install-hook", action="store_true")
    lean_init.set_defaults(func=_cmd_lean_init)
    lean_scan = lean_sub.add_parser("scan")
    lean_scan.add_argument("--staged", action="store_true")
    lean_scan.set_defaults(func=_cmd_lean_scan)
    lean_check = lean_sub.add_parser("check")
    lean_check.add_argument("--staged", action="store_true")
    lean_check.set_defaults(func=_cmd_lean_check)
    lean_hook = lean_sub.add_parser("install-hook")
    lean_hook.set_defaults(func=_cmd_lean_hook)
    lean_compiler_hook = lean_sub.add_parser(
        "install-compiler-hook",
        help="intercept raw lean/lake attempts in managed projects before startup",
    )
    lean_compiler_hook.set_defaults(func=_cmd_lean_compiler_hook)
    lean_component = lean_sub.add_parser(
        "component", help="manage canonical machine-bound Lean semantic components"
    )
    lean_component_sub = lean_component.add_subparsers(
        dest="lean_component_command", required=True
    )
    lean_component_add = lean_component_sub.add_parser(
        "add", help="bind one reusable semantic entity to an existing Lean definition"
    )
    lean_component_add.add_argument("component_id")
    lean_component_add.add_argument("--declaration", required=True)
    lean_component_add.add_argument("--definition", required=True)
    lean_component_add.add_argument(
        "--role",
        action="append",
        required=True,
        choices=sorted(SEMANTIC_COMPONENT_ROLES),
    )
    lean_component_add.add_argument(
        "--materialize-planned",
        "--materialize-reference",
        dest="materialize_planned",
        action="store_true",
        help=(
            "replace an existing planning-only component with this exact Lean "
            "declaration while preserving its semantic definition and roles"
        ),
    )
    lean_component_add.set_defaults(func=_cmd_lean_component_add)
    lean_component_add_reference = lean_component_sub.add_parser(
        "add-reference",
        help="bind a planning-only semantic component to an exact pinned paper definition",
    )
    lean_component_add_reference.add_argument("component_id")
    lean_component_add_reference.add_argument("--reference", required=True)
    lean_component_add_reference.add_argument("--definition", required=True)
    lean_component_add_reference.add_argument(
        "--role",
        action="append",
        required=True,
        choices=sorted(SEMANTIC_COMPONENT_ROLES),
    )
    lean_component_add_reference.set_defaults(func=_cmd_lean_component_add_reference)
    lean_component_add_batch = lean_component_sub.add_parser(
        "add-batch",
        help="atomically register a JSON batch of Lean and reference semantic components",
    )
    lean_component_add_batch.add_argument(
        "--file", required=True, help="project-relative schema-1 component batch JSON"
    )
    lean_component_add_batch.add_argument(
        "--component",
        action="append",
        help="register only this component id from the batch; repeat for a scoped subset",
    )
    lean_component_add_batch.set_defaults(func=_cmd_lean_component_add_batch)
    lean_component_rebind_output = lean_component_sub.add_parser(
        "rebind-output",
        help=(
            "explicitly rebind one stale gate output to the same producer's "
            "current close theorem"
        ),
    )
    lean_component_rebind_output.add_argument("component_id")
    lean_component_rebind_output.add_argument(
        "--to-producer-close",
        action="store_true",
        help="derive the only permitted destination from the producer Lean contract",
    )
    lean_component_rebind_output.set_defaults(
        func=_cmd_lean_component_rebind_output
    )
    lean_component_rebind_declaration = lean_component_sub.add_parser(
        "rebind-declaration",
        help=(
            "atomically repair one stale Lean-definition FQN under active "
            "correction ownership"
        ),
    )
    lean_component_rebind_declaration.add_argument("component_id")
    lean_component_rebind_declaration.add_argument(
        "--from", dest="old_declaration", required=True
    )
    lean_component_rebind_declaration.add_argument(
        "--to", dest="new_declaration", required=True
    )
    lean_component_rebind_declaration.add_argument("--entity", required=True)
    lean_component_rebind_declaration.add_argument("--agent-id", required=True)
    lean_component_rebind_declaration.add_argument("--error-id", required=True)
    lean_component_rebind_declaration.add_argument("--source", required=True)
    lean_component_rebind_declaration.add_argument(
        "--source-sha256", required=True
    )
    lean_component_rebind_declaration.add_argument(
        "--declaration-sha256", required=True
    )
    lean_component_rebind_declaration.set_defaults(
        func=_cmd_lean_component_rebind_declaration
    )
    lean_component_refresh = lean_component_sub.add_parser(
        "refresh",
        help="refresh one existing Lean component hash from the official declaration parser",
    )
    lean_component_refresh.add_argument("component_id")
    lean_component_refresh.set_defaults(func=_cmd_lean_component_refresh)
    lean_component_remove = lean_component_sub.add_parser(
        "remove",
        help="remove one retired semantic component after proving it has no gate or component consumers",
    )
    lean_component_remove.add_argument("component_id")
    lean_component_remove.set_defaults(func=_cmd_lean_component_remove)
    lean_refresh_basis = lean_sub.add_parser(
        "refresh-basis",
        help="refresh all assembly-basis hashes for one gate with the official Lean parser",
    )
    lean_refresh_basis.add_argument("--entity", required=True)
    lean_refresh_basis.add_argument(
        "--resign-existing-review",
        action="store_true",
        help="re-sign the unchanged adversarial review after parser-only hash refresh",
    )
    lean_refresh_basis.set_defaults(func=_cmd_lean_refresh_basis)
    lean_attest = lean_sub.add_parser(
        "attest",
        help="sign a machine-closed gate after an independent adversarial fresh-agent review",
    )
    lean_attest.add_argument("--entity", required=True)
    lean_attest.add_argument("--reviewer", required=True)
    lean_attest.add_argument("--fresh-agent-simulation", required=True)
    lean_attest.add_argument("--failure-probe", required=True)
    lean_attest.add_argument("--black-box-audit", required=True)
    lean_attest.add_argument(
        "--agent-id",
        help="require and validate an active review claim owned by this agent",
    )
    lean_attest.set_defaults(func=_cmd_lean_attest)
    lean_migrate = lean_sub.add_parser(
        "migrate-schema3",
        help="demote legacy schema-2 claims to connected recursive expansion nodes",
    )
    lean_migrate.set_defaults(func=_cmd_lean_migrate_schema3)
    lean_plan = lean_sub.add_parser("plan")
    lean_plan_sub = lean_plan.add_subparsers(dest="lean_plan_command", required=True)
    lean_plan_freeze = lean_plan_sub.add_parser(
        "freeze", help="freeze the complete semantic entity DAG before implementation"
    )
    lean_plan_freeze.add_argument("--root-entity", action="append", required=True)
    lean_plan_freeze.set_defaults(func=_cmd_lean_plan_freeze)
    lean_plan_upgrade_claims = lean_plan_sub.add_parser(
        "upgrade-claims",
        help=(
            "upgrade a legacy frozen generation with claim-scoped contracts "
            "without blessing unrelated in-flight manifests"
        ),
    )
    lean_plan_upgrade_claims.add_argument(
        "--entity",
        action="append",
        default=[],
        help="also publish a claim contract for one entity in the legacy frozen generation",
    )
    lean_plan_upgrade_claims.set_defaults(func=_cmd_lean_plan_upgrade_claims)
    lean_plan_reconcile = lean_plan_sub.add_parser(
        "reconcile",
        help=(
            "refresh derived progress, rebase ambient claims, and reconcile only "
            "explicitly reviewed live contracts without adopting unrelated drift"
        ),
    )
    lean_plan_reconcile.add_argument("--entity", action="append", default=[])
    lean_plan_reconcile.add_argument("--apply", action="store_true")
    lean_plan_reconcile.add_argument(
        "--adopt-decomposed",
        action="store_true",
        help=(
            "batch-adopt unclaimed final-root decomposed children and "
            "target-preserving expansion completions"
        ),
    )
    lean_plan_reconcile.add_argument(
        "--accept-live-contract",
        action="store_true",
        help="adopt the selected entity's reviewed live contract into the compatibility plan",
    )
    lean_plan_reconcile.add_argument("--json", action="store_true")
    lean_plan_reconcile.set_defaults(func=_cmd_lean_plan_reconcile)
    lean_frontier = lean_sub.add_parser(
        "frontier",
        help=(
            "show the lightweight operational frontier; use --strict for the "
            "complete semantic validation scan"
        ),
    )
    lean_frontier.add_argument("--json", action="store_true")
    lean_frontier.add_argument(
        "--all", action="store_true", help="include final-root-unreachable entities"
    )
    lean_frontier.add_argument(
        "--blocked", action="store_true", help="also print dependency-blocked entities"
    )
    lean_frontier.add_argument(
        "--strict",
        action="store_true",
        help="run the full fail-closed Lean semantic graph scan",
    )
    lean_frontier.set_defaults(func=_cmd_lean_frontier)
    lean_status = lean_sub.add_parser(
        "status",
        help="show a fast operational state and frozen-plan drift summary",
    )
    lean_status.add_argument("--json", action="store_true")
    lean_status.set_defaults(func=_cmd_lean_status)
    lean_progress = lean_sub.add_parser(
        "progress",
        help="show final-root completion and frontier counts; optionally watch continuously",
    )
    lean_progress.add_argument("--json", action="store_true")
    lean_progress.add_argument("--watch", action="store_true")
    lean_progress.add_argument("--interval", type=float, default=5.0)
    lean_progress.set_defaults(func=_cmd_lean_progress)
    lean_dedup = lean_sub.add_parser(
        "dedup",
        help=(
            "audit exact semantic duplicates, consume their callers into one canonical "
            "entity, and quarantine retired gate code"
        ),
    )
    lean_dedup_sub = lean_dedup.add_subparsers(
        dest="lean_dedup_command", required=True
    )
    lean_dedup_audit = lean_dedup_sub.add_parser(
        "audit",
        help=(
            "find exact mathematical fingerprint duplicates while tolerating unrelated "
            "in-flight invalid manifests"
        ),
    )
    lean_dedup_audit.add_argument("--json", action="store_true")
    lean_dedup_audit.set_defaults(func=_cmd_lean_dedup_audit)
    lean_dedup_consume = lean_dedup_sub.add_parser(
        "consume",
        help=(
            "rewire one exact duplicate into a canonical entity, quarantine its old "
            "folder, notify interrupted owners, and seal an exact Git milestone"
        ),
    )
    lean_dedup_consume.add_argument("--canonical", required=True)
    lean_dedup_consume.add_argument("--duplicate", required=True)
    lean_dedup_consume.add_argument("--reviewer-id", required=True)
    lean_dedup_consume.add_argument("--reason", required=True)
    lean_dedup_consume.add_argument(
        "--reviewed-definitional-equivalence",
        action="store_true",
        help=(
            "permit retirement of two non-expansion Gates whose exact WORKCARD "
            "targets were independently reviewed as definitionally identical; "
            "the transaction pins both artifact hashes in the retirement record"
        ),
    )
    lean_dedup_consume.add_argument(
        "--reviewed-equivalence-adapter",
        choices=("eq-symm",),
        help=(
            "consume a machine-matched reverse-equality Gate through the explicit "
            "Eq.symm adapter and record that transport in every affected recipe"
        ),
    )
    lean_dedup_consume.add_argument("--json", action="store_true")
    lean_dedup_consume.set_defaults(func=_cmd_lean_dedup_consume)
    lean_dedup_reconcile = lean_dedup_sub.add_parser(
        "reconcile-retired",
        help=(
            "idempotently remove exact stale references to already-retired routes, "
            "including references in schema-incomplete manifests"
        ),
    )
    lean_dedup_reconcile.add_argument(
        "--entity",
        action="append",
        help="retired entity id to reconcile; repeatable, defaults to all retired entities",
    )
    lean_dedup_reconcile.add_argument("--reviewer-id", required=True)
    lean_dedup_reconcile.add_argument("--json", action="store_true")
    lean_dedup_reconcile.set_defaults(func=_cmd_lean_dedup_reconcile_retired)
    lean_dedup_orphan = lean_dedup_sub.add_parser(
        "consume-orphan",
        help=(
            "remote-archive and delete a manifestless orphan whose exact fenced "
            "WORKCARD Gate equals one live canonical gate"
        ),
    )
    lean_dedup_orphan.add_argument("--canonical", required=True)
    lean_dedup_orphan.add_argument("--duplicate", required=True)
    lean_dedup_orphan.add_argument("--folder", required=True)
    lean_dedup_orphan.add_argument("--reviewer-id", required=True)
    lean_dedup_orphan.add_argument("--reason", required=True)
    lean_dedup_orphan.add_argument("--json", action="store_true")
    lean_dedup_orphan.set_defaults(func=_cmd_lean_dedup_consume_orphan)
    lean_evidence = lean_sub.add_parser(
        "evidence",
        help="query the cached existing-theorem reuse index without rescanning Lean",
    )
    lean_evidence_sub = lean_evidence.add_subparsers(
        dest="lean_evidence_command", required=True
    )
    lean_evidence_candidates = lean_evidence_sub.add_parser(
        "candidates",
        help="show a small ranked set of existing declarations for one semantic gate",
    )
    lean_evidence_candidates.add_argument("--entity", required=True)
    lean_evidence_candidates.add_argument("--json", action="store_true")
    lean_evidence_candidates.set_defaults(func=_cmd_lean_evidence_candidates)
    lean_reuse = lean_sub.add_parser(
        "reuse",
        help=(
            "audit or query exact Gate target reuse without searching the Lean tree "
            "per worker"
        ),
    )
    lean_reuse_sub = lean_reuse.add_subparsers(
        dest="lean_reuse_command", required=True
    )
    lean_reuse_audit = lean_reuse_sub.add_parser(
        "audit",
        help="refresh the cheap manifest/WORKCARD exact-target reuse index",
    )
    lean_reuse_audit.add_argument("--entity")
    lean_reuse_audit.add_argument(
        "--register-corrections",
        action="store_true",
        help=(
            "quarantine only the exact duplicate Gate nodes selected by the "
            "deterministic audit"
        ),
    )
    lean_reuse_audit.add_argument(
        "--reviewer-id", default="proof-engine-exact-reuse-audit"
    )
    lean_reuse_audit.add_argument("--json", action="store_true")
    lean_reuse_audit.set_defaults(func=_cmd_lean_reuse_audit)
    lean_reuse_candidates = lean_reuse_sub.add_parser(
        "candidates",
        help="query cached exact-target Gate candidates for one entity",
    )
    lean_reuse_candidates.add_argument("--entity", required=True)
    lean_reuse_candidates.add_argument("--refresh", action="store_true")
    lean_reuse_candidates.add_argument("--json", action="store_true")
    lean_reuse_candidates.set_defaults(func=_cmd_lean_reuse_candidates)
    lean_work = lean_sub.add_parser(
        "work", help="claim, renew, inspect, or release a Lean semantic work node"
    )
    lean_work_sub = lean_work.add_subparsers(dest="lean_work_command", required=True)
    lean_work_claim = lean_work_sub.add_parser("claim")
    lean_work_claim.add_argument("--entity", required=True)
    lean_work_claim.add_argument("--action")
    lean_work_claim.add_argument("--agent-id")
    lean_work_claim.add_argument(
        "--mode",
        choices=[
            "correction",
            "decomposition",
            "expansion",
            "kernelization",
            "review",
        ],
        required=True,
    )
    lean_work_claim.add_argument(
        "--entity-prefix",
        action="append",
        default=[],
        help="allowed descendant entity prefix for a recursive decomposition claim",
    )
    lean_work_claim.add_argument(
        "--folder-prefix",
        action="append",
        default=[],
        help="allowed descendant manifest path prefix for a recursive decomposition claim",
    )
    lean_work_claim.add_argument(
        "--rebase-live-contract",
        action="store_true",
        help=(
            "for a decomposition claim only, explicitly replace the selected stale "
            "frozen parent contract with the reviewed live target before claiming"
        ),
    )
    lean_work_claim.add_argument("--lease-minutes", type=int, default=120)
    lean_work_claim.add_argument(
        "--allow-parallel-claim",
        action="store_true",
        help=(
            "explicitly permit one additional non-correction claim for the same "
            "agent; ordinary workers must finish their current claim first"
        ),
    )
    lean_work_claim.add_argument(
        "--parallel-reason",
        help="required audit reason for --allow-parallel-claim",
    )
    lean_work_claim.set_defaults(func=_cmd_lean_work_claim)
    lean_work_escalate = lean_work_sub.add_parser(
        "escalate",
        help=(
            "atomically quarantine active review/kernel work as a correction, "
            "preserving ownership while exposing a contract error or new black box"
        ),
    )
    lean_work_escalate.add_argument("--entity", required=True)
    lean_work_escalate.add_argument(
        "--kind", choices=["contract-error", "new-black-box"], required=True
    )
    lean_work_escalate.add_argument("--error-id", required=True)
    lean_work_escalate.add_argument("--finding", required=True)
    lean_work_escalate.add_argument("--required-correction", required=True)
    lean_work_escalate.add_argument("--evidence", action="append", required=True)
    lean_work_escalate.add_argument("--agent-id")
    lean_work_escalate.add_argument("--reviewer-id")
    lean_work_escalate.add_argument("--lease-minutes", type=int, default=120)
    lean_work_escalate.set_defaults(func=_cmd_lean_work_escalate)
    lean_work_heartbeat = lean_work_sub.add_parser("heartbeat")
    lean_work_heartbeat.add_argument("--entity", required=True)
    lean_work_heartbeat.add_argument("--action")
    lean_work_heartbeat.add_argument("--agent-id")
    lean_work_heartbeat.add_argument("--lease-minutes", type=int, default=120)
    lean_work_heartbeat.set_defaults(func=_cmd_lean_work_heartbeat)
    lean_work_release = lean_work_sub.add_parser("release")
    lean_work_release.add_argument("--entity", required=True)
    lean_work_release.add_argument("--action")
    lean_work_release.add_argument("--agent-id")
    lean_work_release.add_argument("--message")
    lean_work_release.set_defaults(func=_cmd_lean_work_release)
    lean_work_milestone = lean_work_sub.add_parser(
        "milestone",
        help=(
            "commit every changed file in the exact claimed Git scope without "
            "staging or committing ambient work"
        ),
    )
    lean_work_milestone.add_argument("--entity", required=True)
    lean_work_milestone.add_argument("--action")
    lean_work_milestone.add_argument("--agent-id")
    lean_work_milestone.add_argument("--message")
    lean_work_milestone.add_argument(
        "--runtime-hotfix-path",
        action="append",
        default=[],
        help=(
            "explicit tracked nonsymlink file below .proof-engine/runtime; "
            "correction claims only (repeat at most eight times)"
        ),
    )
    lean_work_milestone.set_defaults(func=_cmd_lean_work_milestone)
    lean_work_complete_decomposition = lean_work_sub.add_parser(
        "complete-decomposition",
        help=(
            "transition one claimed expansion with explicit children and recipe "
            "to atomic/composite open, seal its Git milestone, and release ownership"
        ),
    )
    lean_work_complete_decomposition.add_argument("--entity", required=True)
    lean_work_complete_decomposition.add_argument("--agent-id")
    lean_work_complete_decomposition.add_argument(
        "--to-kind", choices=["atomic", "composite"], required=True
    )
    lean_work_complete_decomposition.add_argument("--message")
    lean_work_complete_decomposition.set_defaults(
        func=_cmd_lean_work_complete_decomposition
    )
    lean_work_complete_wiring = lean_work_sub.add_parser(
        "complete-wiring",
        help=(
            "record the mechanical recipe of a claimed parent whose exact children "
            "and WORKCARD are already explicit, then transition it to composite/open"
        ),
    )
    lean_work_complete_wiring.add_argument("--entity", required=True)
    lean_work_complete_wiring.add_argument("--agent-id")
    lean_work_complete_wiring.add_argument(
        "--resolve-listed-actions",
        action="store_true",
        help=(
            "consume only expansion actions whose exact ENT-* children are already "
            "listed as direct dependencies, and preserve the resolution ledger"
        ),
    )
    lean_work_complete_wiring.add_argument("--message")
    lean_work_complete_wiring.set_defaults(func=_cmd_lean_work_complete_wiring)
    lean_work_backfill = lean_work_sub.add_parser(
        "backfill-kernel-milestone",
        help=(
            "validate an existing kernel receipt/artifact and commit its exact "
            "gate folder without replaying Lean"
        ),
    )
    lean_work_backfill.add_argument("--entity", required=True)
    lean_work_backfill.add_argument("--agent-id")
    lean_work_backfill.add_argument("--message")
    lean_work_backfill.set_defaults(
        func=_cmd_lean_work_backfill_kernel_milestone
    )
    lean_work_list = lean_work_sub.add_parser("list")
    lean_work_list.set_defaults(func=_cmd_lean_work_list)
    lean_work_recover_restart = lean_work_sub.add_parser(
        "recover-host-restart",
        help=(
            "invalidate all process-bound claims, reservations, build leases, "
            "and warm-owner continuities after an explicit machine restart"
        ),
    )
    lean_work_recover_restart.add_argument("--reason", required=True)
    lean_work_recover_restart.add_argument("--confirm-all", action="store_true")
    lean_work_recover_restart.set_defaults(
        func=_cmd_lean_work_recover_host_restart
    )
    lean_work_next = lean_work_sub.add_parser(
        "next",
        help=(
            "continue owned work, recommend nearby work from the agent's recent "
            "six-hour DAG context, then fall back to the global final-root queue"
        ),
    )
    lean_work_next.add_argument("--preflight-ready", action="store_true")
    lean_work_next.add_argument(
        "--mode",
        choices=(
            "correction",
            "expansion",
            "decomposition",
            "kernelization",
            "colonization",
        ),
        help=(
            "return only this work lifecycle after owned/context continuation; "
            "expansion aliases decomposition and colonization aliases kernelization"
        ),
    )
    lean_work_next.add_argument("--limit", type=int, default=1)
    lean_work_next.add_argument(
        "--peek",
        action="store_true",
        help="inspect currently available work without creating a soft reservation",
    )
    lean_work_next.add_argument(
        "--agent-id",
        help=(
            "identity used for recent-context recommendation and the soft "
            "reservation; defaults to the environment or pid"
        ),
    )
    lean_work_next.add_argument(
        "--reservation-seconds",
        type=int,
        default=LEAN_NEXT_RESERVATION_SECONDS,
        help=(
            "soft reservation lifetime for returned nodes "
            f"(default: {LEAN_NEXT_RESERVATION_SECONDS})"
        ),
    )
    lean_work_next.add_argument("--json", action="store_true")
    lean_work_next.set_defaults(func=_cmd_lean_work_next, review_ready=False)
    lean_work_coverage_parser = lean_work_sub.add_parser(
        "coverage",
        help=(
            "report direct claims, decomposition-covered descendants, and "
            "unclaimed work without requiring a full semantic graph scan"
        ),
    )
    lean_work_coverage_parser.add_argument("--json", action="store_true")
    lean_work_coverage_parser.add_argument(
        "--all", action="store_true", help="include completed entities"
    )
    lean_work_coverage_parser.add_argument(
        "--root-only",
        action="store_true",
        help="show only entities reachable from the frozen final roots",
    )
    lean_work_coverage_parser.set_defaults(func=_cmd_lean_work_coverage)
    lean_work_lock_status = lean_work_sub.add_parser(
        "lock-status",
        help=(
            "report active lock holders, queued writers, and recent slow "
            "critical sections without acquiring a project lock"
        ),
    )
    lean_work_lock_status.add_argument("--json", action="store_true")
    lean_work_lock_status.add_argument("--recent", type=int, default=20)
    lean_work_lock_status.set_defaults(func=_cmd_lean_work_lock_status)
    lean_work_drift = lean_work_sub.add_parser(
        "drift",
        help="classify changes as claimed-closure drift or unrelated ambient concurrency",
    )
    lean_work_drift.add_argument("--entity", required=True)
    lean_work_drift.add_argument("--action")
    lean_work_drift.add_argument("--agent-id")
    lean_work_drift.add_argument("--json", action="store_true")
    lean_work_drift.set_defaults(func=_cmd_lean_work_drift)
    lean_contract = lean_sub.add_parser(
        "contract", help="quarantine, inspect, and independently resolve contract errors"
    )
    lean_contract_sub = lean_contract.add_subparsers(
        dest="lean_contract_command", required=True
    )
    lean_contract_flag = lean_contract_sub.add_parser(
        "flag",
        help=(
            "quarantine an unowned or kernel-only semantic contract error; "
            "use work escalate while review/kernelization is actively claimed"
        ),
    )
    lean_contract_flag.add_argument("--entity", required=True)
    lean_contract_flag.add_argument("--error-id", required=True)
    lean_contract_flag.add_argument("--finding", required=True)
    lean_contract_flag.add_argument("--required-correction", required=True)
    lean_contract_flag.add_argument("--evidence", action="append", required=True)
    lean_contract_flag.add_argument("--reviewer-id", required=True)
    lean_contract_flag.add_argument(
        "--agent-id",
        help=(
            "active owner to preserve in place. When omitted, reviewer-id "
            "auto-adopts only its own active claim"
        ),
    )
    lean_contract_flag.add_argument("--lease-minutes", type=int, default=120)
    lean_contract_flag.add_argument(
        "--kind",
        choices=["contract-error", "new-black-box"],
        default="contract-error",
    )
    lean_contract_flag.set_defaults(func=_cmd_lean_contract_flag)
    lean_contract_list = lean_contract_sub.add_parser("list")
    lean_contract_list.add_argument("--json", action="store_true")
    lean_contract_list.set_defaults(func=_cmd_lean_contract_list)
    lean_contract_resolve = lean_contract_sub.add_parser(
        "resolve",
        help=(
            "resolve a correction and continue the same owner; reviewer/evidence "
            "default to the owner and exact live manifest"
        ),
    )
    lean_contract_resolve.add_argument("--entity", required=True)
    lean_contract_resolve.add_argument("--error-id", required=True)
    lean_contract_resolve.add_argument("--agent-id")
    lean_contract_resolve.add_argument("--reviewer-id")
    lean_contract_resolve.add_argument(
        "--resolution",
        choices=[
            "corrected-contract",
            "engine-false-positive",
            "reclassified-existing-producer",
            "reclassified-expansion",
            "retired",
        ],
        required=True,
    )
    lean_contract_resolve.add_argument("--review-evidence")
    lean_contract_resolve.add_argument("--review-evidence-sha256")
    lean_contract_resolve.add_argument("--runtime-defect-id")
    lean_contract_resolve.add_argument("--runtime-fix-evidence")
    lean_contract_resolve.add_argument(
        "--entity-prefix",
        action="append",
        default=[],
        help=(
            "same-owner decomposition entity containment prefix; required and "
            "repeatable for reclassified-expansion"
        ),
    )
    lean_contract_resolve.add_argument(
        "--folder-prefix",
        action="append",
        default=[],
        help=(
            "same-owner decomposition folder containment prefix; required and "
            "repeatable for reclassified-expansion"
        ),
    )
    lean_contract_resolve.set_defaults(func=_cmd_lean_contract_resolve)
    lean_contract_retire_set = lean_contract_sub.add_parser(
        "retire-set",
        help=(
            "atomically retire one independently reviewed zero-consumer internal "
            "Gate subgraph under an active correction anchor"
        ),
    )
    lean_contract_retire_set.add_argument("--anchor-entity", required=True)
    lean_contract_retire_set.add_argument("--error-id", required=True)
    lean_contract_retire_set.add_argument("--agent-id")
    lean_contract_retire_set.add_argument("--reviewer-id", required=True)
    lean_contract_retire_set.add_argument("--review-evidence", required=True)
    lean_contract_retire_set.add_argument(
        "--review-evidence-sha256", required=True
    )
    lean_contract_retire_set.add_argument("--transaction-evidence", required=True)
    lean_contract_retire_set.add_argument(
        "--transaction-evidence-sha256", required=True
    )
    lean_contract_retire_set.add_argument(
        "--entity", action="append", required=True
    )
    lean_contract_retire_set.add_argument("--entity-prefix", required=True)
    lean_contract_retire_set.add_argument("--folder-prefix", required=True)
    lean_contract_retire_set.add_argument("--surviving-entity", required=True)
    lean_contract_retire_set.add_argument(
        "--surviving-manifest-sha256", required=True
    )
    lean_contract_retire_set.set_defaults(func=_cmd_lean_contract_retire_set)
    lean_contract_propose = lean_contract_sub.add_parser(
        "propose-proof-closure",
        help=(
            "generate a read-only parser-backed proposal for proof-only external "
            "basis declarations and recipe bindings"
        ),
    )
    lean_contract_propose.add_argument("--entity", required=True)
    lean_contract_propose.add_argument("--agent-id")
    lean_contract_propose.add_argument(
        "--output",
        help=(
            "project-relative JSON output path; defaults to the generated "
            "proof-closure proposal cache"
        ),
    )
    lean_contract_propose.add_argument("--json", action="store_true")
    lean_contract_propose.set_defaults(
        func=_cmd_lean_contract_propose_proof_closure
    )
    lean_contract_metadata = lean_contract_sub.add_parser(
        "propose-metadata-plumbing",
        help=(
            "batch-lint deterministic component/output/order/recipe metadata; "
            "optionally normalize safe unclaimed pre-attestation manifests"
        ),
    )
    lean_contract_metadata_actions = lean_contract_metadata.add_mutually_exclusive_group()
    lean_contract_metadata_actions.add_argument(
        "--apply",
        action="store_true",
        help=(
            "atomically apply only presentation-order normalizations to "
            "unclaimed, non-kernel, unattested entities without active corrections; "
            "cross-entity output rebinds remain review-only"
        ),
    )
    lean_contract_metadata_actions.add_argument(
        "--resume-audit",
        action="store_true",
        help=(
            "resume only the frozen-plan hash reconciliation recorded by the "
            "last metadata apply audit; do not rewrite manifests"
        ),
    )
    lean_contract_metadata.add_argument(
        "--entity",
        action="append",
        help="limit proposals/application to one entity; repeatable",
    )
    lean_contract_metadata.add_argument(
        "--kind",
        action="append",
        choices=sorted(
            LEAN_METADATA_PRESENTATION_KINDS
            | {"same-producer-planned-output-rebind"}
        ),
        help="limit proposals/application to one metadata kind; repeatable",
    )
    lean_contract_metadata.add_argument("--json", action="store_true")
    lean_contract_metadata.set_defaults(
        func=_cmd_lean_contract_propose_metadata_plumbing
    )
    lean_draft_build = lean_sub.add_parser(
        "draft-build",
        help=(
            "compatibility command for hash-pinned focused checkers: compile one "
            "exact module below the configured Lean root with the standard strict flags"
        ),
    )
    lean_draft_build.add_argument("--module", required=True)
    lean_draft_build.add_argument("--memory", type=int, default=16384)
    lean_draft_build.set_defaults(func=_cmd_lean_draft_build)
    lean_build = lean_sub.add_parser(
        "build",
        help=(
            "preflight and compile one owned semantic gate once; when its exact "
            "formalization check is registered, cache that same run for promotion"
        ),
    )
    lean_build.add_argument("--entity", required=True)
    lean_build.add_argument("--agent-id")
    lean_build.add_argument(
        "--preflight-only",
        action="store_true",
        help="validate the focused build contract without starting Lean",
    )
    lean_build.set_defaults(func=_cmd_lean_build)
    lean_verify = lean_sub.add_parser(
        "verify",
        help=(
            "promote one entity kernel-only, reusing the owner's exact build/check "
            "evidence by default and running Lean only when no valid cache exists"
        ),
    )
    lean_verify.add_argument("--entity", required=True)
    lean_verify.add_argument("--check", required=True)
    lean_verify.add_argument("--agent-id")
    lean_verify.add_argument(
        "--promote-only",
        action="store_true",
        help=(
            "reuse an exact successful formalization-check receipt cached by a "
            "prior build or verify attempt; never start Lean"
        ),
    )
    lean_verify.add_argument(
        "--reverify",
        action="store_true",
        help=(
            "replay a current formalization check for an already kernel-only "
            "entity and atomically replace stale receipt/artifact evidence"
        ),
    )
    lean_verify.set_defaults(func=_cmd_lean_verify)

    claim = sub.add_parser("claim")
    claim_sub = claim.add_subparsers(dest="claim_command", required=True)
    claim_add = claim_sub.add_parser("add")
    claim_add.add_argument("claim_id")
    claim_add.add_argument("--title", required=True)
    claim_add.add_argument("--object", required=True)
    claim_add.add_argument("--scope", required=True)
    claim_add.add_argument("--normalization", required=True)
    claim_add.set_defaults(func=_cmd_claim_add)
    claim_exhaust = claim_sub.add_parser("exhaust")
    claim_exhaust.add_argument("claim_id")
    claim_exhaust.add_argument(
        "--basis",
        choices=["finite-complete-enumeration", "logical-classification"],
        required=True,
    )
    claim_exhaust.add_argument("--reason", required=True)
    claim_exhaust.add_argument("--evidence", required=True)
    claim_exhaust.add_argument(
        "--certified-at",
        help=(
            "fixed ISO-8601 timestamp included in the exact exhaustion subject; "
            "required with --assertion-manifest"
        ),
    )
    claim_exhaust.add_argument(
        "--assertion-manifest",
        help=(
            "JSON assertion_evidence object for the exact exhaustion subject; "
            "required by the default negative machine policy"
        ),
    )
    claim_exhaust.set_defaults(func=_cmd_claim_exhaust)
    claim_declared = claim_sub.add_parser(
        "assertion-declared",
        help="bind a declared problem or explicit hypothesis root to exact statement bytes",
    )
    claim_declared.add_argument("claim_id")
    claim_declared.add_argument("--statement", required=True)
    claim_declared.add_argument("--clause", required=True)
    claim_declared.add_argument("--replace", action="store_true")
    claim_declared.set_defaults(func=_cmd_claim_assertion_declared)
    claim_reopen = claim_sub.add_parser("reopen")
    claim_reopen.add_argument("claim_id")
    claim_reopen.set_defaults(func=_cmd_claim_reopen)

    edge = sub.add_parser("edge")
    edge_sub = edge.add_subparsers(dest="edge_command", required=True)
    edge_add = edge_sub.add_parser("add")
    edge_add.add_argument("edge_id")
    edge_add.add_argument("--title", required=True)
    edge_add.add_argument("--input", action="append", required=True)
    edge_add.add_argument("--output", required=True)
    edge_add.add_argument("--acceptance", required=True)
    edge_add.set_defaults(func=_cmd_edge_add)
    edge_correct = edge_sub.add_parser(
        "correct",
        help="correct one edge identity with an inventory-complete contract supersession",
    )
    edge_correct.add_argument("edge_id")
    edge_correct.add_argument("--title", required=True)
    edge_correct.add_argument("--acceptance", required=True)
    edge_correct.add_argument("--check", action="append", required=True)
    edge_correct.add_argument("--route", action="append", required=True)
    edge_correct.add_argument(
        "--supersedes-definition-contract", action="append", required=True
    )
    edge_correct.add_argument("--contract-correction-definition", required=True)
    edge_correct.set_defaults(func=_cmd_edge_correct)
    edge_assertion = edge_sub.add_parser(
        "assertion-machine",
        help="attach exact machine assertion evidence after all checks pin one manifest",
    )
    edge_assertion.add_argument("edge_id")
    edge_assertion.add_argument("--statement", required=True)
    edge_assertion.add_argument("--binding-manifest", required=True)
    edge_assertion.add_argument("--check", action="append", required=True)
    edge_assertion.add_argument("--reference", action="append", default=[])
    edge_assertion.add_argument("--reference-contract-manifest")
    edge_assertion.add_argument(
        "--refresh",
        action="store_true",
        help=(
            "repin existing machine assertion evidence after its exact statement or "
            "binding manifest changes; earned evidence must be invalidated and "
            "re-transitioned"
        ),
    )
    edge_assertion.set_defaults(func=_cmd_edge_assertion_machine)
    edge_kernel_bind = edge_sub.add_parser(
        "kernel-bind",
        help="bind one candidate edge to a current exact Lean kernel entity",
    )
    edge_kernel_bind.add_argument("edge_id")
    edge_kernel_bind.add_argument("--entity-id", required=True)
    edge_kernel_bind.set_defaults(func=_cmd_edge_kernel_bind)
    edge_review = edge_sub.add_parser(
        "review",
        help="attach a hash-bound independent review to one candidate edge",
    )
    edge_review.add_argument("edge_id")
    edge_review.add_argument("--reviewer-id", required=True)
    edge_review.add_argument("--artifact", required=True)
    edge_review.set_defaults(func=_cmd_edge_independent_review)
    for name in ("activate", "release", "candidate", "reopen", "retire"):
        action = edge_sub.add_parser(name)
        action.add_argument("edge_id")
        if name in {"activate", "reopen"}:
            action.add_argument("--owner")
        if name == "reopen":
            action.add_argument(
                "--reason",
                required=True,
                help=(
                    "mathematical or evidentiary reason for invalidating the "
                    "candidate evidence"
                ),
            )
        if name == "retire":
            action.add_argument("--reason", required=True)
            action.add_argument(
                "--basis",
                choices=["finite-complete-enumeration", "logical-classification"],
                required=True,
            )
            action.add_argument("--evidence", required=True)
            action.add_argument(
                "--certified-at",
                help=(
                    "fixed ISO-8601 timestamp included in the exact exhaustion "
                    "subject; required with --assertion-manifest"
                ),
            )
            action.add_argument(
                "--assertion-manifest",
                help=(
                    "JSON assertion_evidence object for the exact exhaustion "
                    "subject; required by the default negative machine policy"
                ),
            )
        action.set_defaults(func=lambda args, action=name: _edge_lifecycle(args, action))
    evidence = edge_sub.add_parser("evidence")
    evidence.add_argument("edge_id")
    evidence.add_argument("category", choices=sorted(EVIDENCE_CATEGORIES))
    evidence.add_argument("evidence_id")
    evidence.set_defaults(func=_cmd_edge_evidence)
    evidence_set = edge_sub.add_parser(
        "evidence-set", help="replace one edge evidence category by an exact id set"
    )
    evidence_set.add_argument("edge_id")
    evidence_set.add_argument("category", choices=sorted(EVIDENCE_CATEGORIES))
    evidence_set.add_argument("--id", dest="evidence_id", action="append", required=True)
    evidence_set.set_defaults(func=_cmd_edge_evidence_set)

    attribution = sub.add_parser(
        "attribution",
        help="record statement authorship separately from proof or patch authorship",
    )
    attribution_sub = attribution.add_subparsers(
        dest="attribution_command", required=True
    )
    attribution_set = attribution_sub.add_parser("set")
    attribution_set.add_argument("subject_type", choices=["claim", "edge"])
    attribution_set.add_argument("subject_id")
    attribution_set.add_argument(
        "--file", required=True, help="project-relative attribution JSON object"
    )
    attribution_set.set_defaults(func=_cmd_attribution_set)

    definition = sub.add_parser(
        "definition",
        help=(
            "register immutable per-symbol mathematical definitions and exact "
            "consumer input-surface contracts"
        ),
    )
    definition_sub = definition.add_subparsers(
        dest="definition_command", required=True
    )
    definition_import = definition_sub.add_parser(
        "import",
        help=(
            "atomically append a manifest of definitions/contracts; existing ids "
            "cannot be refreshed or replaced"
        ),
    )
    definition_import.add_argument("--manifest", required=True)
    definition_import.set_defaults(func=_cmd_definition_import)
    definition_list = definition_sub.add_parser("list")
    definition_list.add_argument("--json", action="store_true")
    definition_list.set_defaults(func=_cmd_definition_list)

    reference = sub.add_parser("reference")
    reference_sub = reference.add_subparsers(dest="reference_command", required=True)
    pin = reference_sub.add_parser("pin")
    pin.add_argument("reference_id")
    pin.add_argument("--edge", required=True)
    pin.add_argument("--path", required=True)
    pin.add_argument("--kind", default="literature")
    pin.add_argument("--locator", required=True)
    pin.add_argument("--anchor", action="append", default=[])
    pin.add_argument("--taint", action="append", default=[])
    pin.add_argument(
        "--contract",
        help="JSON source-signature contract for the cited theorem",
    )
    pin.set_defaults(func=_cmd_reference_pin)
    refresh_reference = reference_sub.add_parser(
        "refresh",
        help=(
            "repin corrected bytes of an existing reference while preserving its "
            "path, kind, locator, anchors, taint, contract, and graph attachment"
        ),
    )
    refresh_reference.add_argument("reference_id")
    refresh_reference.add_argument(
        "--reason",
        required=True,
        help="non-empty correction reason recorded in refresh_history",
    )
    refresh_reference.set_defaults(func=_cmd_reference_refresh)

    checker = sub.add_parser("checker")
    checker_sub = checker.add_subparsers(dest="checker_command", required=True)
    register = checker_sub.add_parser("register")
    register.add_argument("check_id")
    register.add_argument("--edge", required=True)
    register.add_argument(
        "--kind",
        choices=["formalization", "certificate", "sat", "script"],
        required=True,
    )
    register.add_argument(
        "--sat-manifest",
        help="SAT gate manifest; required exactly when --kind sat",
    )
    register.add_argument(
        "--semantic-interface-manifest",
        help=(
            "sealed machine/semantic manifest; required by enforce policy for "
            "formalization and defaults to --sat-manifest for SAT"
        ),
    )
    register.add_argument(
        "--analytic-object-contract",
        help=(
            "exact source-slot/object/principal/coefficient manifest; it is pinned "
            "as an input and attached to the checker"
        ),
    )
    register.add_argument("--cwd", default=".")
    register.add_argument("--input", action="append", required=True)
    register.add_argument("--forbidden-token", action="append", default=[])
    register.add_argument("--assumption", action="append", default=[])
    register.add_argument("--timeout", type=int, default=600)
    register.add_argument("--required-stdout-regex")
    register.add_argument(
        "--replace",
        action="store_true",
        help="replace one already attached check id while repinning every input hash",
    )
    register.add_argument(
        "--supersedes-definition-contract",
        action="append",
        default=[],
        help=(
            "immutable definition contract intentionally superseded by this replacement; "
            "repeat and enumerate every drifting contract"
        ),
    )
    register.add_argument(
        "--contract-correction-definition",
        help=(
            "immutable correction definition whose dependency closure contains every "
            "superseded contract inventory"
        ),
    )
    register.add_argument(
        "--command",
        nargs=argparse.REMAINDER,
        required=True,
        help="checker command and arguments; keep this option last",
    )
    register.set_defaults(func=_cmd_check_register)
    refresh = checker_sub.add_parser(
        "refresh",
        help="repin the current bytes of an existing check without redefining it",
    )
    refresh.add_argument("check_id")
    refresh.set_defaults(func=_cmd_check_refresh)
    pin_input = checker_sub.add_parser(
        "pin-input",
        help="append one exact checker input pin without redefining its consumer identity",
    )
    pin_input.add_argument("check_id")
    pin_input.add_argument("--input", required=True)
    pin_input.set_defaults(func=_cmd_check_pin_input)
    analytic_outputs = checker_sub.add_parser(
        "set-analytic-outputs",
        help="bind a checker to exact immutable analytic output definitions",
    )
    analytic_outputs.add_argument("check_id")
    analytic_outputs.add_argument(
        "--definition-id",
        action="append",
        required=True,
        help="immutable definition produced by this checker; repeat for each output",
    )
    analytic_outputs.add_argument(
        "--evidence-scope",
        choices=("support-only", "full-producer"),
        default="support-only",
        help=(
            "scope of the analytic evidence; support-only is fail-closed and cannot "
            "discharge a full analytic ledger when the project requires scoped evidence"
        ),
    )
    analytic_outputs.set_defaults(func=_cmd_check_set_analytic_outputs)
    analytic_contract = checker_sub.add_parser(
        "set-analytic-object-contract",
        help="attach one already pinned exact analytic-object contract to a checker",
    )
    analytic_contract.add_argument("check_id")
    analytic_contract.add_argument("--manifest", required=True)
    analytic_contract.set_defaults(func=_cmd_check_set_analytic_object_contract)

    binding = sub.add_parser("binding")
    binding_sub = binding.add_subparsers(dest="binding_command", required=True)
    binding_add = binding_sub.add_parser("add")
    binding_add.add_argument("binding_id")
    binding_add.add_argument("--edge", required=True)
    binding_add.add_argument("--object", required=True)
    binding_add.add_argument("--statement", required=True)
    binding_add.add_argument(
        "--source",
        help="canonical manuscript or specification source for the bound statement",
    )
    binding_add.add_argument(
        "--reference",
        action="append",
        default=[],
        help=(
            "cited reference id; repeat for multiple sources. Omit only for a "
            "project-produced proof whose edge sets requirements.references=false"
        ),
    )
    binding_add.add_argument(
        "--reference-contract-manifest",
        help="JSON mapping every cited source requirement into the consumer",
    )
    binding_add.add_argument("--check", action="append", required=True)
    binding_add.add_argument("--notes", default="")
    binding_add.set_defaults(func=_cmd_binding_add)
    binding_refresh = binding_sub.add_parser(
        "refresh", help="repin corrected binding artifacts with an audit reason"
    )
    binding_refresh.add_argument("binding_id")
    binding_refresh.add_argument("--reason", required=True)
    binding_refresh.set_defaults(func=_cmd_binding_refresh)
    binding_add_check = binding_sub.add_parser(
        "add-check", help="add one registered checker to exact binding coverage"
    )
    binding_add_check.add_argument("binding_id")
    binding_add_check.add_argument("--check", dest="check_id", required=True)
    binding_add_check.set_defaults(func=_cmd_binding_add_check)

    strength = sub.add_parser("strength")
    strength_sub = strength.add_subparsers(dest="strength_command", required=True)
    strength_add = strength_sub.add_parser("add")
    strength_add.add_argument("strength_id")
    strength_add.add_argument("--edge", required=True)
    strength_add.add_argument("--mode", choices=["exact", "stronger"], default="exact")
    strength_add.add_argument("--evidence", required=True)
    strength_add.set_defaults(func=_cmd_strength_add)
    strength_refresh = strength_sub.add_parser(
        "refresh", help="repin corrected strength evidence with an audit reason"
    )
    strength_refresh.add_argument("strength_id")
    strength_refresh.add_argument("--reason", required=True)
    strength_refresh.set_defaults(func=_cmd_strength_refresh)

    scope = sub.add_parser("scope")
    scope_sub = scope.add_subparsers(dest="scope_command", required=True)
    scope_add = scope_sub.add_parser("approve")
    scope_add.add_argument("scope_id")
    scope_add.add_argument("--edge", required=True)
    scope_add.add_argument("--classification", choices=["direct-target", "supporting", "nontarget"])
    scope_add.add_argument("--allow-direct-target", action="store_true")
    scope_add.add_argument("--reviewer", required=True)
    scope_add.add_argument("--evidence", required=True)
    scope_add.set_defaults(func=_cmd_scope_approve)
    scope_refresh = scope_sub.add_parser(
        "refresh", help="repin corrected scope evidence with an audit reason"
    )
    scope_refresh.add_argument("scope_id")
    scope_refresh.add_argument("--reason", required=True)
    scope_refresh.add_argument(
        "--accept-edge-correction",
        action="store_true",
        help=(
            "rebind acceptance/output hashes only when the edge carries an "
            "explicit immutable definition-contract supersession"
        ),
    )
    scope_refresh.set_defaults(func=_cmd_scope_refresh)

    resource = sub.add_parser("resource")
    resource_sub = resource.add_subparsers(dest="resource_command", required=True)
    resource_add = resource_sub.add_parser("add")
    resource_add.add_argument("resource_id")
    resource_add.add_argument("--kind", required=True)
    resource_add.add_argument("--capacity", required=True)
    resource_add.set_defaults(func=_cmd_resource_add)
    consume = resource_sub.add_parser("consume")
    consume.add_argument("consumption_id")
    consume.add_argument("--edge", required=True)
    consume.add_argument("--resource", required=True)
    consume.add_argument("--amount", required=True)
    consume.add_argument("--unique-key", required=True)
    consume.add_argument("--evidence", required=True)
    consume.set_defaults(func=_cmd_resource_consume)

    route = sub.add_parser("route")
    route_sub = route.add_subparsers(dest="route_command", required=True)
    route_add = route_sub.add_parser("register")
    route_add.add_argument("route_id")
    route_add.add_argument("--edge", required=True)
    route_add.add_argument(
        "--status",
        choices=[
            "unclaimed",
            "active",
            "candidate",
            "earned",
            "retired",
            "superseded",
        ],
        default="unclaimed",
    )
    route_add.add_argument("--object", required=True)
    route_add.add_argument("--transform", required=True)
    route_add.add_argument("--interface", required=True)
    route_add.add_argument("--failure", required=True)
    route_add.add_argument("--reason", default="")
    route_add.add_argument(
        "--lineage-kind",
        choices=["root", "child", "rollback", "merge", "alternative"],
        default="root",
    )
    route_add.add_argument(
        "--predecessor",
        action="append",
        default=[],
        help="immediate predecessor route id; repeat for a merge",
    )
    route_add.add_argument("--evidence", required=True)
    route_add.set_defaults(func=_cmd_route_register)
    route_retire = route_sub.add_parser("retire")
    route_retire.add_argument("route_id")
    route_retire.add_argument("--reason", required=True)
    route_retire.add_argument("--evidence", required=True)
    route_retire.set_defaults(func=_cmd_route_retire)
    route_attest_retirement = route_sub.add_parser(
        "attest-retirement",
        help=(
            "replace invalid positive evidence with reviewed negative evidence "
            "for a retired or superseded route"
        ),
    )
    route_attest_retirement.add_argument("route_id")
    route_attest_retirement.add_argument("--reviewer", required=True)
    route_attest_retirement.add_argument("--scope", required=True)
    route_attest_retirement.add_argument("--replace", action="store_true")
    route_attest_retirement.set_defaults(func=_cmd_route_attest_retirement)
    route_refresh = route_sub.add_parser(
        "refresh",
        help=(
            "repin corrected bytes at an existing route evidence path while "
            "preserving fingerprint, status, lineage, edge, and review metadata"
        ),
    )
    route_refresh.add_argument("route_id")
    route_refresh.add_argument("--reason", required=True)
    route_refresh.set_defaults(func=_cmd_route_refresh)
    route_integrity = route_sub.add_parser(
        "set-analytic-integrity",
        help=(
            "pin an object/principal/strength/normalizer/producer ledger; "
            "enforced projects reject positive analytic routes without it"
        ),
    )
    route_integrity.add_argument("route_id")
    route_integrity.add_argument("--manifest", required=True)
    route_integrity.set_defaults(func=_cmd_route_set_analytic_integrity)
    route_activate = route_sub.add_parser("activate")
    route_activate.add_argument("route_id")
    route_activate.add_argument("--owner", required=True)
    route_activate.set_defaults(func=_cmd_route_activate)
    route_release = route_sub.add_parser("release")
    route_release.add_argument("route_id")
    route_release.set_defaults(func=_cmd_route_release)

    transition = sub.add_parser("transition")
    transition_sub = transition.add_subparsers(dest="transition_command", required=True)
    prepare = transition_sub.add_parser("prepare")
    prepare.add_argument("edge_id")
    prepare.add_argument("--output", type=Path)
    prepare.set_defaults(func=_cmd_transition_prepare)
    apply = transition_sub.add_parser("apply")
    apply.add_argument("manifest", type=Path)
    apply.set_defaults(func=_cmd_transition_apply)
    invalidate = transition_sub.add_parser(
        "invalidate",
        help="reopen an earned edge through pinned adversarial correction evidence",
    )
    invalidate.add_argument("edge_id")
    invalidate.add_argument("--evidence", type=Path, required=True)
    invalidate.add_argument("--reason", required=True)
    invalidate.add_argument("--owner", required=True)
    invalidate.add_argument("--correction-definition", required=True)
    invalidate.set_defaults(func=_cmd_transition_invalidate)
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = _build_parser()
    args = parser.parse_args(argv)
    try:
        return int(args.func(args))
    except ProofEngineError as exc:
        print(f"proof-engine: FAIL: {exc}", file=sys.stderr)
        return 2
    except KeyboardInterrupt:
        print("proof-engine: interrupted", file=sys.stderr)
        return 130


if __name__ == "__main__":
    raise SystemExit(main())
