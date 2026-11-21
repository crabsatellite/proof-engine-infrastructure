from __future__ import annotations

from collections import Counter
from collections import defaultdict
from typing import Any

from .io import canonical_bytes, sha256_json, utc_now
from .model import graph_status, minimal_open_paths


def _route_lifecycle(
    graph: dict[str, Any], routes: dict[str, Any] | None
) -> tuple[list[str], list[str]]:
    """Return locally dead edges and edges that still have a live route.

    Route death never retires its logical edge.  An edge with only dead
    registered routes is an explicit scheduling signal to branch or register a
    new method, not evidence that the edge or its output claim is impossible.
    """
    if not isinstance(routes, dict):
        return [], []
    by_edge: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for route in routes.get("routes", []):
        if isinstance(route, dict) and isinstance(route.get("edge_id"), str):
            by_edge[route["edge_id"]].append(route)
    locally_dead: list[str] = []
    live: list[str] = []
    for edge in graph["edges"]:
        if edge["status"] == "retired":
            continue
        attached = by_edge.get(edge["id"], [])
        if not attached:
            continue
        if all(route.get("status") in {"retired", "superseded"} for route in attached):
            locally_dead.append(edge["id"])
        else:
            live.append(edge["id"])
    return sorted(locally_dead), sorted(live)


def _route_lineage(
    routes: dict[str, Any] | None,
) -> tuple[list[str], list[str], list[str]]:
    """Return explicit roots, leaves, and live leaves of the route forest."""
    if not isinstance(routes, dict):
        return [], [], []
    items = {
        route["id"]: route
        for route in routes.get("routes", [])
        if isinstance(route, dict) and isinstance(route.get("id"), str)
    }
    successors: dict[str, set[str]] = {route_id: set() for route_id in items}
    roots: list[str] = []
    for route_id, route in items.items():
        predecessors = route.get("predecessor_route_ids", [])
        if not predecessors:
            roots.append(route_id)
        for predecessor_id in predecessors:
            if predecessor_id in successors:
                successors[predecessor_id].add(route_id)
    leaves = sorted(route_id for route_id, children in successors.items() if not children)
    dead_statuses = {"retired", "superseded"}
    live_leaves = sorted(
        route_id
        for route_id, route in items.items()
        if route.get("status") not in dead_statuses
        and not any(
            items[child_id].get("status") not in dead_statuses
            for child_id in successors[route_id]
        )
    )
    return sorted(roots), leaves, live_leaves


def build_status(
    graph: dict[str, Any],
    *,
    routes: dict[str, Any] | None = None,
    generated_at: str | None = None,
    gate_notes: list[str] | None = None,
    assurance: dict[str, Any] | None = None,
) -> dict[str, Any]:
    status = graph_status(graph)
    counts = Counter(edge["status"] for edge in graph["edges"])
    certified_exhausted = sorted(
        claim["id"] for claim in graph["claims"] if "exhaustion" in claim
    )
    locally_dead_edges, live_route_edges = _route_lifecycle(graph, routes)
    route_roots, route_leaves, live_route_leaves = _route_lineage(routes)
    incoming: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for edge in graph["edges"]:
        incoming[edge["output"]].append(edge)
    expansion_required: list[str] = []
    for claim in graph["claims"]:
        claim_id = claim["id"]
        if claim_id in status.reachable or claim_id in certified_exhausted:
            continue
        alternatives = incoming.get(claim_id, [])
        if alternatives and all(edge["status"] == "retired" for edge in alternatives):
            expansion_required.append(claim_id)
    target_exhausted = graph["target_claim_id"] in certified_exhausted
    notes = list(gate_notes or [])
    semantic_interface_state = (
        "audit"
        if any(note.startswith("semantic interface audit only:") for note in notes)
        else "off"
        if "semantic interface gate: off" in notes
        else "enforce"
        if any(note.startswith("semantic interface gate passed:") for note in notes)
        else "unknown"
    )
    independent_review_state = (
        "opted-out"
        if any(note.startswith("independent review opt-out:") for note in notes)
        else "enforced"
        if any(note.startswith("independent review gate passed:") for note in notes)
        else "unknown"
    )
    assurance_payload = (
        dict(assurance)
        if isinstance(assurance, dict)
        else {
            "machine_verification": "pending",
            "independent_review": independent_review_state,
            "label": (
                "closed-graph-unverified" if status.target_closed else "open"
            ),
        }
    )
    return {
        "schema_version": 1,
        "generated_at": generated_at or utc_now(),
        "graph_id": graph["graph_id"],
        "graph_sha256": sha256_json(graph),
        "target_claim_id": graph["target_claim_id"],
        "target_closed": status.target_closed,
        "target_exhausted": target_exhausted,
        "research_state": (
            "closed" if status.target_closed else "exhausted" if target_exhausted else "open"
        ),
        "semantic_interface_state": semantic_interface_state,
        "independent_review_state": independent_review_state,
        "assurance": assurance_payload,
        "assurance_label": assurance_payload.get("label", "unknown"),
        "gate_notes": notes,
        "reachable_claim_ids": sorted(status.reachable),
        "certified_exhausted_claim_ids": certified_exhausted,
        "expansion_required_claim_ids": sorted(expansion_required),
        "edge_status_counts": dict(sorted(counts.items())),
        "frontier_edge_ids": sorted(edge["id"] for edge in status.frontier),
        "route_local_dead_edge_ids": locally_dead_edges,
        "live_route_edge_ids": live_route_edges,
        "route_lineage_root_ids": route_roots,
        "route_lineage_leaf_ids": route_leaves,
        "live_route_lineage_leaf_ids": live_route_leaves,
        "minimal_open_paths": minimal_open_paths(graph),
        "close_rule": (
            "The target is closed exactly when it is reachable from root claims "
            "through earned hyperedges. Candidate, active, unclaimed, and retired "
            "edges contribute no reachability."
        ),
        "death_rule": (
            "A retired route is branch-local negative evidence. An edge is exhausted "
            "only by an exact all-route exhaustion certificate, and a claim is "
            "exhausted only by an exact all-incoming-edge certificate. Missing or "
            "unregistered alternatives keep the research state open."
        ),
    }


def render_markdown(payload: dict[str, Any]) -> str:
    state = payload["research_state"].upper()
    lines = [
        f"# Proof graph status: {state}",
        "",
        f"- Graph: `{payload['graph_id']}`",
        f"- Target: `{payload['target_claim_id']}`",
        f"- Generated: `{payload['generated_at']}`",
        f"- Graph SHA-256: `{payload['graph_sha256']}`",
        f"- Semantic interface: `{payload.get('semantic_interface_state', 'unknown')}`",
        f"- Independent review: `{payload.get('independent_review_state', 'unknown')}`",
        f"- Assurance: `{payload.get('assurance_label', 'unknown')}`",
        f"- Reachable claims: `{len(payload['reachable_claim_ids'])}`",
        f"- Frontier edges: `{len(payload['frontier_edge_ids'])}`",
    ]
    gate_notes = payload.get("gate_notes", [])
    if gate_notes:
        lines.extend(["", "## Gate notes", ""])
        lines.extend(f"- {note}" for note in gate_notes)
    lines.extend(["", "## Edge lifecycle counts", ""])
    for name, count in payload["edge_status_counts"].items():
        lines.append(f"- `{name}`: {count}")
    lines.extend(["", "## Current frontier", ""])
    if payload["frontier_edge_ids"]:
        lines.extend(f"- `{edge_id}`" for edge_id in payload["frontier_edge_ids"])
    else:
        lines.append("- None")
    lines.extend(["", "## Live route-tree leaves", ""])
    if payload["live_route_lineage_leaf_ids"]:
        lines.extend(
            f"- `{route_id}`" for route_id in payload["live_route_lineage_leaf_ids"]
        )
    else:
        lines.append("- None")
    lines.extend(["", "## Branch-local deaths", ""])
    if payload["route_local_dead_edge_ids"]:
        lines.extend(f"- `{edge_id}`" for edge_id in payload["route_local_dead_edge_ids"])
    else:
        lines.append("- None")
    lines.extend(["", "## Expansion required", ""])
    if payload["expansion_required_claim_ids"]:
        lines.extend(f"- `{claim_id}`" for claim_id in payload["expansion_required_claim_ids"])
    else:
        lines.append("- None")
    lines.extend(
        [
            "",
            "## Close rule",
            "",
            payload["close_rule"],
            "",
            "## Death rule",
            "",
            payload["death_rule"],
            "",
        ]
    )
    return "\n".join(lines)


def status_files(
    graph: dict[str, Any],
    routes: dict[str, Any] | None = None,
    gate_notes: list[str] | None = None,
    assurance: dict[str, Any] | None = None,
) -> tuple[bytes, bytes, dict[str, Any]]:
    payload = build_status(
        graph,
        routes=routes,
        gate_notes=gate_notes,
        assurance=assurance,
    )
    return canonical_bytes(payload), render_markdown(payload).encode("utf-8"), payload
