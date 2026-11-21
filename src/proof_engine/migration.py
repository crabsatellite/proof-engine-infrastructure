from __future__ import annotations

from pathlib import Path
from typing import Any

from .errors import ValidationError
from .installer import _config
from .io import canonical_bytes, load_json, project_relative, sha256_bytes, utc_now
from .model import validate_graph


EVIDENCE_CATEGORIES = (
    "references",
    "checks",
    "bindings",
    "strengths",
    "scopes",
    "resources",
    "routes",
)


def _legacy_id(item: Any, label: str) -> str:
    if not isinstance(item, dict):
        raise ValidationError(f"legacy {label} must be an object")
    value = item.get("id")
    if not isinstance(value, str) or not value.strip():
        raise ValidationError(f"legacy {label} has no id")
    return value


def _retirement_reason(edge: dict[str, Any]) -> str:
    scope = edge.get("scope_contract", {})
    role = scope.get("role") if isinstance(scope, dict) else None
    fingerprint = edge.get("route_fingerprint", {})
    failure = fingerprint.get("failure") if isinstance(fingerprint, dict) else None
    pieces = [str(value).strip() for value in (role, failure) if str(value or "").strip()]
    return "; ".join(pieces) or "legacy route released without earned evidence"


def _edge_is_retired(edge: dict[str, Any]) -> bool:
    scope = edge.get("scope_contract", {})
    if not isinstance(scope, dict):
        return False
    action = str(scope.get("recommended_action", ""))
    role = str(scope.get("role", ""))
    return action == "retire-unclaimable" or role.startswith("retired-")


def build_legacy_v3_initial_data(
    project_root: Path,
    legacy_graph_path: Path,
    *,
    project_id: str,
    target_claim_id: str,
    normalization: str,
    origin: str,
    allowed_check_kinds: list[str] | None = None,
    forbidden_input_prefixes: list[str] | None = None,
) -> tuple[dict[str, bytes], dict[str, Any]]:
    """Translate the copied schema-v3 graph into project-owned v1 data.

    The adapter deliberately imports no earned state. Released implementations
    become retired route evidence, while reusable proof obligations remain
    unclaimed unless their old scope contract explicitly made them unclaimable.
    """

    project_root = project_root.resolve()
    legacy_graph_path = legacy_graph_path.resolve()
    try:
        legacy_graph_path.relative_to(project_root)
    except ValueError as exc:
        raise ValidationError("legacy graph must be inside the target project") from exc
    legacy = load_json(legacy_graph_path)
    if not isinstance(legacy, dict) or legacy.get("schema_version") != 3:
        raise ValidationError("legacy graph adapter requires schema_version 3")
    claims_raw = legacy.get("claims")
    edges_raw = legacy.get("edges")
    roots = legacy.get("root_claim_ids")
    if not isinstance(claims_raw, list) or not isinstance(edges_raw, list):
        raise ValidationError("legacy graph claims and edges must be arrays")
    if not isinstance(roots, list) or not all(isinstance(value, str) for value in roots):
        raise ValidationError("legacy root_claim_ids must be a string array")

    claim_ids = {_legacy_id(item, "claim") for item in claims_raw}
    if target_claim_id not in claim_ids:
        raise ValidationError(f"legacy graph has no requested target claim: {target_claim_id}")
    if any(root not in claim_ids for root in roots):
        raise ValidationError("legacy graph has an unknown root claim")
    if not normalization.strip():
        raise ValidationError("normalization must be nonempty")

    graph_id = str(legacy.get("graph_id") or f"{project_id}-proof-graph")
    claims: list[dict[str, Any]] = []
    for item in claims_raw:
        claim_id = _legacy_id(item, "claim")
        kind = "root" if claim_id in roots else "target" if claim_id == target_claim_id else "intermediate"
        scope = (
            "declared-background"
            if kind == "root"
            else "exact-project-target"
            if kind == "target"
            else f"intermediate:{claim_id}"
        )
        claims.append(
            {
                "id": claim_id,
                "title": str(item.get("title") or claim_id),
                "kind": kind,
                "semantic_profile": {
                    "object": graph_id,
                    "scope": scope,
                    "normalization": normalization,
                },
                "legacy": {
                    "kind": item.get("kind"),
                    "evidence_label": item.get("evidence_label"),
                    "closure_label": item.get("closure_label"),
                },
            }
        )

    edges: list[dict[str, Any]] = []
    routes: list[dict[str, Any]] = []
    legacy_status_counts: dict[str, int] = {}
    retired_edges: list[str] = []
    downgraded_edges: list[str] = []
    snapshot_relative = ".proof-engine/migration/legacy-proof-graph-v3.json"
    snapshot_sha = sha256_bytes(legacy_graph_path.read_bytes())
    for item in edges_raw:
        edge_id = _legacy_id(item, "edge")
        claim = item.get("claim", {})
        legacy_status = str(claim.get("status", "unclaimed")) if isinstance(claim, dict) else "unclaimed"
        legacy_status_counts[legacy_status] = legacy_status_counts.get(legacy_status, 0) + 1
        if legacy_status == "earned":
            raise ValidationError(
                f"legacy edge {edge_id} is earned; replay it through an atomic transition"
            )
        legacy_retired = _edge_is_retired(item)
        # A legacy route failure is not evidence that the logical edge is
        # exhausted.  Import the edge as open and preserve the old failure only
        # in the route registry.
        status = "unclaimed"
        if legacy_retired:
            retired_edges.append(edge_id)
        if legacy_status != status:
            downgraded_edges.append(edge_id)
        edge: dict[str, Any] = {
            "id": edge_id,
            "title": str(item.get("title") or edge_id),
            "inputs": item.get("inputs"),
            "output": item.get("output"),
            "status": status,
            "owner": None,
            "acceptance": str(item.get("acceptance") or "legacy acceptance contract"),
            "workspace": str(item.get("subproject") or f".proof-engine/workspaces/{edge_id}"),
            "taint": [],
            "evidence": {key: [] for key in EVIDENCE_CATEGORIES},
            "legacy": {
                "status": legacy_status,
                "entry_files": item.get("entry_files", []),
                "scope_contract": item.get("scope_contract"),
                "resource_contract": item.get("resource_contract"),
                "resource_requirement_contract": item.get("resource_requirement_contract"),
            },
        }
        edges.append(edge)

        fingerprint = item.get("route_fingerprint")
        if not isinstance(fingerprint, dict):
            raise ValidationError(f"legacy edge {edge_id} has no route fingerprint")
        reason = _retirement_reason(item)
        routes.append(
            {
                "id": f"LEGACY-ROUTE-{edge_id}",
                "edge_id": edge_id,
                "status": "retired",
                "lineage_kind": "root",
                "predecessor_route_ids": [],
                "fingerprint": fingerprint,
                "reason": reason,
                "evidence_path": snapshot_relative,
                "evidence_sha256": snapshot_sha,
            }
        )

    graph = {
        "schema_version": 1,
        "graph_id": graph_id,
        "target_claim_id": target_claim_id,
        "root_claim_ids": roots,
        "claims": claims,
        "edges": edges,
        "close_rule": (
            "The exact project target is closed only when reachable from declared "
            "roots through atomically earned hyperedges. Legacy statuses import no reachability."
        ),
        "migration": {
            "adapter": "legacy-schema-v3",
            "legacy_manuscript_target_claim_id": legacy.get("manuscript_target_claim_id"),
            "legacy_project_target_claim_id": legacy.get("project_target_claim_id"),
        },
    }
    validate_graph(graph)

    source_relative = project_relative(project_root, legacy_graph_path)
    receipt = {
        "schema_version": 1,
        "adapter": "legacy-schema-v3",
        "migrated_at": utc_now(),
        "source_path": source_relative,
        "source_sha256": snapshot_sha,
        "snapshot_path": snapshot_relative,
        "project_target_claim_id": target_claim_id,
        "claim_count": len(claims),
        "edge_count": len(edges),
        "route_fingerprint_count": len(routes),
        "earned_edge_count": 0,
        "legacy_status_counts": dict(sorted(legacy_status_counts.items())),
        "retired_edge_ids": sorted(retired_edges),
        "downgraded_edge_ids": sorted(downgraded_edges),
        "invariants": [
            "no legacy status imports earned reachability",
            "every legacy route fingerprint is retained with negative evidence",
            "the requested exact project target remains open",
        ],
    }
    config = _config(
        project_id,
        origin,
        allowed_check_kinds=allowed_check_kinds,
        forbidden_input_prefixes=forbidden_input_prefixes,
        semantic_interface_mode="audit",
    )
    payloads = {
        ".proof-engine/config.json": canonical_bytes(config),
        ".proof-engine/data/graph.json": canonical_bytes(graph),
        ".proof-engine/data/references.json": canonical_bytes({"schema_version": 1, "references": []}),
        ".proof-engine/data/checks.json": canonical_bytes({"schema_version": 1, "checks": []}),
        ".proof-engine/data/bindings.json": canonical_bytes({"schema_version": 1, "bindings": []}),
        ".proof-engine/data/strengths.json": canonical_bytes({"schema_version": 1, "strengths": []}),
        ".proof-engine/data/scopes.json": canonical_bytes({"schema_version": 1, "scopes": []}),
        ".proof-engine/data/resources.json": canonical_bytes(
            {"schema_version": 1, "resources": [], "consumptions": []}
        ),
        ".proof-engine/data/routes.json": canonical_bytes({"schema_version": 1, "routes": routes}),
        ".proof-engine/build.json": canonical_bytes(
            {"schema_version": 1, "required_documents": [], "steps": []}
        ),
        snapshot_relative: legacy_graph_path.read_bytes(),
        ".proof-engine/migration/receipt.json": canonical_bytes(receipt),
    }
    return payloads, receipt
