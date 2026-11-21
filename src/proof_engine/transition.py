from __future__ import annotations

import copy
import re
from datetime import datetime
from pathlib import Path
from typing import Any

from .errors import ValidationError
from .gates import REGISTRY_PATHS, GateReport, check_project
from .io import (
    atomic_write_batch,
    atomic_write_json,
    canonical_bytes,
    load_json,
    project_relative,
    registry_lock,
    resolve_inside,
    sha256_bytes,
    sha256_file,
    sha256_json,
    utc_now,
)
from .model import edge_index, reachable_claims, validate_graph
from .paths import ProjectPaths
from .status import status_files
from .trust_policy import (
    edge_review_contract_sha256,
    independent_review_policy,
    machine_assurance,
    validate_independent_edge_review,
)


def _safe(value: str) -> str:
    return re.sub(r"[^A-Za-z0-9_.-]+", "-", value).strip("-") or "transition"


def _require_new_machine_evidence_after_invalidation(edge: dict[str, Any]) -> None:
    """Prevent a revoked edge from being re-earned by repinning the old proof."""

    invalidation = edge.get("transition_invalidation")
    if not isinstance(invalidation, dict):
        return
    previous = invalidation.get("previous_assertion_evidence")
    current = edge.get("assertion_evidence")
    if not isinstance(previous, dict) or not isinstance(current, dict):
        raise ValidationError(
            f"edge {edge.get('id')} was invalidated and requires fresh machine "
            "assertion evidence"
        )
    previous_checks = {
        value for value in previous.get("check_ids", []) if isinstance(value, str)
    }
    current_checks = {
        value for value in current.get("check_ids", []) if isinstance(value, str)
    }
    new_checks = current_checks - previous_checks
    if not new_checks:
        correction = invalidation.get("correction_definition_id", "the correction")
        raise ValidationError(
            f"edge {edge.get('id')} was invalidated by {correction}; re-earning "
            "requires at least one new machine check, not a refresh or prose repin "
            "of the previous check set"
        )


def state_hashes(paths: ProjectPaths) -> dict[str, str]:
    result = {
        "config.json": sha256_file(paths.config_path),
        "install.json": sha256_file(paths.install_record),
        "graph.json": sha256_file(paths.graph),
    }
    for name in REGISTRY_PATHS:
        result[f"{name}.json"] = sha256_file(getattr(paths, name))
    return result


def prepare(paths: ProjectPaths, edge_id: str, output: Path | None = None) -> Path:
    report = check_project(paths, run_checks=False, prospective_edge=edge_id)
    graph = report.graph
    edge = edge_index(graph)[edge_id]
    if edge["status"] != "candidate":
        raise ValidationError(
            f"edge {edge_id} must be candidate before transition preparation"
        )
    _require_new_machine_evidence_after_invalidation(edge)
    reachable = reachable_claims(graph)
    missing = sorted(set(edge["inputs"]) - reachable)
    if missing:
        raise ValidationError(
            f"edge {edge_id} inputs are not reachable: {', '.join(missing)}"
        )
    review_policy = independent_review_policy(paths.config.get("policy", {}))
    review = (
        validate_independent_edge_review(paths.root, edge)
        if review_policy["enabled"]
        else None
    )
    prepared_at = utc_now()
    payload = {
        "schema_version": 1,
        "kind": "candidate-to-earned",
        "edge_id": edge_id,
        "prepared_at": prepared_at,
        "project_id": paths.config["project_id"],
        "engine_version": load_json(paths.install_record)["version"],
        "state_hashes": state_hashes(paths),
        "prospective_output_claim_id": edge["output"],
        "prospective_target_closed": edge["output"] == graph["target_claim_id"],
        "evidence": copy.deepcopy(edge.get("evidence", {})),
        "assurance": machine_assurance(
            review_policy,
            review=review,
            machine_verification="pending",
            policy_reduced_reasons=report.policy_reduced_reasons,
        ),
        "rule": (
            "This file authorizes no status change by itself. Apply must replay "
            "all gates against these exact state hashes in one live transaction."
        ),
    }
    if output is None:
        stamp = prepared_at.replace(":", "").replace("+00:00", "Z")
        output = paths.transitions_dir / "pending" / f"{_safe(edge_id)}-{stamp}.json"
    else:
        output = (output if output.is_absolute() else paths.root / output).resolve()
        try:
            output.relative_to(paths.root)
        except ValueError as exc:
            raise ValidationError("transition manifest must stay inside the project") from exc
    atomic_write_json(output, payload)
    return output


def _compare_state(paths: ProjectPaths, expected: dict[str, Any]) -> None:
    current = state_hashes(paths)
    if current != expected:
        changed = sorted(
            key for key in set(current) | set(expected) if current.get(key) != expected.get(key)
        )
        raise ValidationError(
            "prepared transition is stale; changed state: " + ", ".join(changed)
        )


def _receipt(
    paths: ProjectPaths,
    prepared_path: Path,
    prepared: dict[str, Any],
    report: GateReport,
    graph_before: dict[str, Any],
    graph_after: dict[str, Any],
    routes_after: dict[str, Any],
    receipt_path: Path,
) -> dict[str, Any]:
    edge = edge_index(graph_before)[prepared["edge_id"]]
    review_policy = independent_review_policy(paths.config.get("policy", {}))
    review = (
        validate_independent_edge_review(paths.root, edge)
        if review_policy["enabled"]
        else None
    )
    machine_receipts = sorted(report.checks_run, key=lambda item: item.check_id)
    check_rows = report.registries.get("checks", {}).get("checks", [])
    checks = {
        row.get("id"): row
        for row in check_rows
        if isinstance(row, dict) and isinstance(row.get("id"), str)
    }
    executed_check_ids = [item.check_id for item in machine_receipts]
    if executed_check_ids != sorted(set(executed_check_ids)):
        raise ValidationError("transition machine check ids must be sorted and unique")
    missing_check_contracts = sorted(set(executed_check_ids) - set(checks))
    if missing_check_contracts:
        raise ValidationError(
            "transition lost registered check contracts: "
            + ", ".join(missing_check_contracts)
        )
    assertion_evidence = edge_index(graph_after)[prepared["edge_id"]].get(
        "assertion_evidence"
    )
    return {
        "schema_version": 1,
        "kind": "earned-transition-receipt",
        "transition_id": receipt_path.stem,
        "edge_id": prepared["edge_id"],
        "earned_at": edge_index(graph_after)[prepared["edge_id"]].get(
            "earned_at"
        ),
        "earned_edge_contract_sha256": edge_review_contract_sha256(
            edge_index(graph_after)[prepared["edge_id"]]
        ),
        "applied_at": utc_now(),
        "prepared_manifest": project_relative(paths.root, prepared_path),
        "prepared_manifest_sha256": sha256_file(prepared_path),
        "engine_version": load_json(paths.install_record)["version"],
        "state_hashes_before": prepared["state_hashes"],
        "graph_sha256_before": sha256_json(graph_before),
        "graph_sha256_after_transition_fields_before_receipt_pin": sha256_json(
            graph_after
        ),
        "routes_sha256_after": sha256_json(routes_after),
        "gate_notes": report.notes,
        "machine_check_receipts": [item.as_json() for item in machine_receipts],
        "required_machine_check_ids": executed_check_ids,
        "machine_check_contract_sha256s": {
            check_id: sha256_json(checks[check_id])
            for check_id in executed_check_ids
        },
        "positive_assertion_evidence_sha256": (
            sha256_json(assertion_evidence)
            if isinstance(assertion_evidence, dict)
            else None
        ),
        "assurance": machine_assurance(
            review_policy,
            review=review,
            policy_reduced_reasons=report.policy_reduced_reasons,
        ),
        "kernel_composition": report.kernel_composition_by_edge.get(
            prepared["edge_id"]
        ),
        "target_closed_after": graph_after["target_claim_id"] in reachable_claims(graph_after),
        "atomicity_rule": (
            "The reachability-bearing graph was committed last. Any failed gate "
            "left the graph unchanged."
        ),
    }


def apply(paths: ProjectPaths, prepared_path: Path) -> Path:
    prepared_path = (
        prepared_path if prepared_path.is_absolute() else paths.root / prepared_path
    ).resolve()
    try:
        prepared_path.relative_to(paths.root)
    except ValueError as exc:
        raise ValidationError("transition manifest must be inside the project") from exc
    prepared = load_json(prepared_path)
    if not isinstance(prepared, dict) or prepared.get("schema_version") != 1:
        raise ValidationError("transition manifest schema_version must be 1")
    if prepared.get("kind") != "candidate-to-earned":
        raise ValidationError("transition manifest has the wrong kind")
    edge_id = prepared.get("edge_id")
    if not isinstance(edge_id, str):
        raise ValidationError("transition manifest has no edge_id")

    with registry_lock(paths.lock):
        _compare_state(paths, prepared.get("state_hashes", {}))
        graph_before = load_json(paths.graph)
        validate_graph(graph_before)
        edge = edge_index(graph_before).get(edge_id)
        if edge is None or edge["status"] != "candidate":
            raise ValidationError(f"edge {edge_id} is no longer a candidate")
        _require_new_machine_evidence_after_invalidation(edge)
        missing = sorted(set(edge["inputs"]) - reachable_claims(graph_before))
        if missing:
            raise ValidationError(
                f"edge {edge_id} inputs are no longer reachable: {', '.join(missing)}"
            )
        prepared_at = prepared.get("prepared_at")
        if not isinstance(prepared_at, str):
            raise ValidationError("transition manifest has no prepared_at timestamp")
        try:
            fresh_after_unix_ns = int(
                datetime.fromisoformat(prepared_at.replace("Z", "+00:00")).timestamp()
                * 1_000_000_000
            )
        except ValueError as exc:
            raise ValidationError(
                "transition manifest prepared_at timestamp is malformed"
            ) from exc
        # Each exact successful check is checkpointed immediately.  Retrying the
        # same immutable prepared manifest reuses only receipts completed after
        # its preparation time, preserving official freshness without replaying
        # an already checked proof cone after a later check or host session fails.
        report = check_project(
            paths,
            run_checks=True,
            prospective_edge=edge_id,
            incremental_checks=True,
            check_fresh_after_unix_ns=fresh_after_unix_ns,
            check_jobs=1,
        )
        graph_after = copy.deepcopy(graph_before)
        promoted = edge_index(graph_after)[edge_id]
        promoted["status"] = "earned"
        promoted["owner"] = None
        promoted["earned_at"] = utc_now()

        stamp = promoted["earned_at"].replace(":", "").replace("+00:00", "Z")
        receipt_path = (
            paths.transitions_dir / "receipts" / f"{_safe(edge_id)}-{stamp}.json"
        )
        promoted["transition_receipt"] = project_relative(paths.engine_dir, receipt_path)
        routes_after = copy.deepcopy(report.registries["routes"])
        selected_routes = set(promoted.get("evidence", {}).get("routes", []))
        for route in routes_after["routes"]:
            if route["id"] in selected_routes:
                route["status"] = "earned"
                route["earned_at"] = promoted["earned_at"]
        validate_graph(graph_after)
        receipt = _receipt(
            paths,
            prepared_path,
            prepared,
            report,
            graph_before,
            graph_after,
            routes_after,
            receipt_path,
        )
        receipt_bytes = canonical_bytes(receipt)
        promoted["transition_receipt_sha256"] = sha256_bytes(receipt_bytes)
        validate_graph(graph_after)
        post_transition_assurance = report.assurance
        if (
            receipt["target_closed_after"]
            and promoted.get("output") == graph_after["target_claim_id"]
            and isinstance(receipt.get("kernel_composition"), dict)
            and receipt["kernel_composition"].get("assembly_root") is True
        ):
            post_transition_assurance = receipt["assurance"]
        status_json, status_md, _ = status_files(
            graph_after,
            routes_after,
            report.notes,
            post_transition_assurance,
        )
        atomic_write_batch(
            {
                receipt_path: receipt_bytes,
                paths.generated_dir / "status.json": status_json,
                paths.generated_dir / "status.md": status_md,
                paths.routes: canonical_bytes(routes_after),
                paths.graph: canonical_bytes(graph_after),
            },
            commit_last=paths.graph,
        )
        prepared_path.unlink(missing_ok=True)
        return receipt_path


def invalidate(
    paths: ProjectPaths,
    edge_id: str,
    *,
    evidence_path: Path,
    reason: str,
    owner: str,
    correction_definition_id: str,
) -> Path:
    """Atomically revoke one earned transition while preserving its receipt."""

    reason = reason.strip()
    owner = owner.strip()
    if not reason or not owner:
        raise ValidationError("transition invalidation requires nonempty reason and owner")
    evidence_path = (
        evidence_path if evidence_path.is_absolute() else paths.root / evidence_path
    ).resolve()
    try:
        evidence_path.relative_to(paths.root)
    except ValueError as exc:
        raise ValidationError("transition invalidation evidence must stay inside project") from exc
    if not evidence_path.is_file():
        raise ValidationError("transition invalidation evidence must be a file")

    with registry_lock(paths.lock):
        definitions = load_json(paths.definitions).get("definitions", [])
        known_definitions = {
            row.get("id") for row in definitions if isinstance(row, dict)
        }
        if correction_definition_id not in known_definitions:
            raise ValidationError(
                f"unknown transition correction definition: {correction_definition_id}"
            )
        graph = load_json(paths.graph)
        validate_graph(graph)
        edge = edge_index(graph).get(edge_id)
        if edge is None or edge.get("status") != "earned":
            raise ValidationError(f"edge {edge_id} is not earned")
        old_receipt = edge.get("transition_receipt")
        if not isinstance(old_receipt, str) or not old_receipt:
            raise ValidationError(f"earned edge {edge_id} has no transition receipt")
        receipt_path = resolve_inside(paths.engine_dir, old_receipt, must_exist=True)
        evidence_pin = {
            "path": project_relative(paths.root, evidence_path),
            "sha256": sha256_file(evidence_path),
        }
        invalidated_at = utc_now()
        previous_assertion = edge.pop("assertion_evidence", None)
        previous_earned_at = edge.pop("earned_at", None)
        edge.pop("transition_receipt", None)
        edge.pop("transition_receipt_sha256", None)
        edge["status"] = "active"
        edge["owner"] = owner
        edge["transition_invalidation"] = {
            "invalidated_at": invalidated_at,
            "reason": reason,
            "correction_definition_id": correction_definition_id,
            "evidence": evidence_pin,
            "previous_transition_receipt": old_receipt,
            "previous_transition_receipt_sha256": sha256_file(receipt_path),
            "previous_earned_at": previous_earned_at,
            "previous_assertion_evidence": previous_assertion,
        }

        routes_payload = load_json(paths.routes)
        selected_routes = set(edge.get("evidence", {}).get("routes", []))
        for route in routes_payload.get("routes", []):
            if route.get("id") in selected_routes and route.get("status") == "earned":
                route["status"] = "active"
                route.pop("earned_at", None)
                route["transition_invalidation"] = {
                    "invalidated_at": invalidated_at,
                    "reason": reason,
                    "correction_definition_id": correction_definition_id,
                    "evidence": evidence_pin,
                    "previous_earned_at": previous_earned_at,
                }

        stamp = invalidated_at.replace(":", "").replace("+00:00", "Z")
        invalidation_path = (
            paths.transitions_dir / "invalidations" / f"{_safe(edge_id)}-{stamp}.json"
        )
        invalidation = {
            "schema_version": 1,
            "kind": "earned-transition-invalidation",
            "edge_id": edge_id,
            "invalidated_at": invalidated_at,
            "reason": reason,
            "owner": owner,
            "correction_definition_id": correction_definition_id,
            "evidence": evidence_pin,
            "previous_transition_receipt": old_receipt,
            "previous_transition_receipt_sha256": sha256_file(receipt_path),
            "atomicity_rule": (
                "The historical earned receipt is preserved; routes and graph are "
                "reopened atomically with the reachability-bearing graph committed last."
            ),
        }
        validate_graph(graph)
        status_json, status_md, _ = status_files(graph, routes_payload)
        atomic_write_batch(
            {
                invalidation_path: canonical_bytes(invalidation),
                paths.generated_dir / "status.json": status_json,
                paths.generated_dir / "status.md": status_md,
                paths.routes: canonical_bytes(routes_payload),
                paths.graph: canonical_bytes(graph),
            },
            commit_last=paths.graph,
        )
        return invalidation_path
