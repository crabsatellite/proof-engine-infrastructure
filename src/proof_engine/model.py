from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from pathlib import PurePosixPath
from typing import Any, Iterable

from .errors import ValidationError


EDGE_STATUSES = {"unclaimed", "active", "candidate", "earned", "retired"}
CLAIM_KINDS = {"root", "intermediate", "target"}
STATEMENT_ORIGINS = {"external-source", "project", "mixed", "standard-background"}
PROOF_ORIGINS = {"external-source", "project", "mixed", "standard-background", "none"}
PROJECT_CONTRIBUTIONS = {
    "audit",
    "formalization",
    "new-proof",
    "new-result",
    "patch",
    "problem-formulation",
    "reproduction",
}
EXHAUSTION_BASES = {"finite-complete-enumeration", "logical-classification"}


def validate_exhaustion(
    value: Any,
    label: str,
    *,
    scope: str,
    coverage_field: str,
) -> None:
    """Validate a pinned certificate that a branch family is complete and dead.

    A failed route is ordinary negative evidence.  Exhaustion is deliberately a
    separate, stronger assertion: the certificate must say what finite family
    it covers and why that family is complete.  Project gates verify the pinned
    evidence hash and exact graph/route coverage.
    """
    if not isinstance(value, dict):
        raise ValidationError(f"{label}.exhaustion must be an object")
    required = {
        "schema_version",
        "scope",
        coverage_field,
        "basis",
        "reason",
        "evidence_path",
        "evidence_sha256",
        "certified_at",
    }
    missing = sorted(required - value.keys())
    if missing:
        raise ValidationError(
            f"{label}.exhaustion is missing keys: {', '.join(missing)}"
        )
    if value["schema_version"] != 1:
        raise ValidationError(f"{label}.exhaustion schema_version must be 1")
    if value["scope"] != scope:
        raise ValidationError(f"{label}.exhaustion scope must be {scope}")
    covered = value[coverage_field]
    if not isinstance(covered, list) or not covered or not all(
        isinstance(item, str) and item.strip() for item in covered
    ):
        raise ValidationError(
            f"{label}.exhaustion.{coverage_field} must be a nonempty string array"
        )
    if covered != sorted(set(covered)):
        raise ValidationError(
            f"{label}.exhaustion.{coverage_field} must be sorted and unique"
        )
    if value["basis"] not in EXHAUSTION_BASES:
        raise ValidationError(f"{label}.exhaustion has invalid basis")
    for field_name in ("reason", "evidence_path", "certified_at"):
        if not isinstance(value[field_name], str) or not value[field_name].strip():
            raise ValidationError(f"{label}.exhaustion.{field_name} must be nonempty")
    digest = value["evidence_sha256"]
    if not isinstance(digest, str) or len(digest) != 64 or any(
        character not in "0123456789abcdef" for character in digest
    ):
        raise ValidationError(f"{label}.exhaustion.evidence_sha256 is invalid")


def _ids(items: Iterable[dict[str, Any]], label: str) -> dict[str, dict[str, Any]]:
    result: dict[str, dict[str, Any]] = {}
    for index, item in enumerate(items):
        item_id = item.get("id")
        if not isinstance(item_id, str) or not item_id.strip():
            raise ValidationError(f"{label}[{index}] has no nonempty id")
        if item_id in result:
            raise ValidationError(f"duplicate {label} id: {item_id}")
        result[item_id] = item
    return result


def validate_attribution(value: Any, label: str) -> None:
    """Validate authorship/provenance without treating it as proof evidence.

    Attribution deliberately distinguishes the origin of a statement from the
    origin of its justification.  ``source_reference_ids`` are provenance links;
    they do not attach those references as positive evidence to an edge.
    """
    if not isinstance(value, dict):
        raise ValidationError(f"{label}.attribution must be an object")
    required = {
        "statement_origin",
        "proof_origin",
        "external_creators",
        "project_creators",
        "source_reference_ids",
        "project_contributions",
        "note",
    }
    missing = sorted(required - value.keys())
    if missing:
        raise ValidationError(
            f"{label}.attribution is missing keys: {', '.join(missing)}"
        )
    if value["statement_origin"] not in STATEMENT_ORIGINS:
        raise ValidationError(f"{label}.attribution.statement_origin is invalid")
    if value["proof_origin"] not in PROOF_ORIGINS:
        raise ValidationError(f"{label}.attribution.proof_origin is invalid")

    for field_name in ("external_creators", "project_creators", "source_reference_ids"):
        items = value[field_name]
        if not isinstance(items, list) or not all(
            isinstance(item, str) and item.strip() for item in items
        ):
            raise ValidationError(f"{label}.attribution.{field_name} must be a string array")
        if items != sorted(set(items)):
            raise ValidationError(
                f"{label}.attribution.{field_name} must be sorted and unique"
            )

    contributions = value["project_contributions"]
    if not isinstance(contributions, list) or not all(
        isinstance(item, str) and item in PROJECT_CONTRIBUTIONS for item in contributions
    ):
        raise ValidationError(
            f"{label}.attribution.project_contributions is invalid"
        )
    if contributions != sorted(set(contributions)):
        raise ValidationError(
            f"{label}.attribution.project_contributions must be sorted and unique"
        )
    if not isinstance(value["note"], str) or not value["note"].strip():
        raise ValidationError(f"{label}.attribution.note must be nonempty")

    external_origin = (
        value["statement_origin"] in {"external-source", "mixed"}
        or value["proof_origin"] in {"external-source", "mixed"}
    )
    if external_origin and not value["external_creators"]:
        raise ValidationError(
            f"{label}.attribution external or mixed origin has no external_creators"
        )
    if external_origin and not value["source_reference_ids"]:
        raise ValidationError(
            f"{label}.attribution external or mixed origin has no source_reference_ids"
        )
    project_origin = (
        value["statement_origin"] in {"project", "mixed"}
        or value["proof_origin"] in {"project", "mixed"}
        or bool(contributions)
    )
    if project_origin and not value["project_creators"]:
        raise ValidationError(
            f"{label}.attribution project work has no project_creators"
        )


def validate_graph(graph: Any) -> None:
    if not isinstance(graph, dict):
        raise ValidationError("graph must be a JSON object")
    required = {
        "schema_version",
        "graph_id",
        "target_claim_id",
        "root_claim_ids",
        "claims",
        "edges",
    }
    missing = sorted(required - graph.keys())
    if missing:
        raise ValidationError(f"graph is missing keys: {', '.join(missing)}")
    if graph["schema_version"] != 1:
        raise ValidationError("graph schema_version must be 1")
    if not isinstance(graph["claims"], list) or not isinstance(graph["edges"], list):
        raise ValidationError("graph claims and edges must be arrays")
    claims = _ids(graph["claims"], "claim")
    edges = _ids(graph["edges"], "edge")
    roots = graph["root_claim_ids"]
    target = graph["target_claim_id"]
    if not isinstance(roots, list) or not roots:
        raise ValidationError("graph must declare at least one root claim")
    if len(set(roots)) != len(roots):
        raise ValidationError("graph root_claim_ids contains duplicates")
    for claim_id in roots:
        if claim_id not in claims:
            raise ValidationError(f"unknown root claim: {claim_id}")
        if claims[claim_id].get("kind") != "root":
            raise ValidationError(f"root claim has non-root kind: {claim_id}")
    if target not in claims:
        raise ValidationError(f"unknown target claim: {target}")
    if target in roots:
        raise ValidationError("target claim may not also be a root claim")
    if claims[target].get("kind") != "target":
        raise ValidationError("target_claim_id must point to a target-kind claim")

    for claim_id, claim in claims.items():
        if claim.get("kind") not in CLAIM_KINDS:
            raise ValidationError(f"claim {claim_id} has invalid kind")
        if not isinstance(claim.get("title"), str) or not claim["title"].strip():
            raise ValidationError(f"claim {claim_id} has no title")
        if claim["kind"] == "root" and claim_id not in roots:
            raise ValidationError(f"root-kind claim is absent from root_claim_ids: {claim_id}")
        profile = claim.get("semantic_profile")
        if not isinstance(profile, dict):
            raise ValidationError(f"claim {claim_id} has no semantic_profile")
        for field_name in ("object", "scope", "normalization"):
            if not isinstance(profile.get(field_name), str) or not profile[field_name].strip():
                raise ValidationError(
                    f"claim {claim_id} semantic_profile.{field_name} is missing"
                )
        if "attribution" in claim:
            validate_attribution(claim["attribution"], f"claim {claim_id}")
        if "exhaustion" in claim:
            if claim["kind"] == "root":
                raise ValidationError(f"root claim {claim_id} may not be exhausted")
            validate_exhaustion(
                claim["exhaustion"],
                f"claim {claim_id}",
                scope="claim-incoming-edges",
                coverage_field="covered_incoming_edge_ids",
            )

    adjacency: dict[str, set[str]] = defaultdict(set)
    incoming: dict[str, int] = defaultdict(int)
    live_consumers: dict[str, list[str]] = defaultdict(list)
    live_workspaces: dict[str, str] = {}
    active_owners: dict[str, str] = {}
    for edge_id, edge in edges.items():
        inputs = edge.get("inputs")
        output = edge.get("output")
        status = edge.get("status")
        if not isinstance(inputs, list) or not inputs:
            raise ValidationError(f"edge {edge_id} must have nonempty inputs")
        if len(set(inputs)) != len(inputs):
            raise ValidationError(f"edge {edge_id} has duplicate inputs")
        unknown = [claim_id for claim_id in [*inputs, output] if claim_id not in claims]
        if unknown:
            raise ValidationError(
                f"edge {edge_id} references unknown claims: {', '.join(unknown)}"
            )
        if output in inputs:
            raise ValidationError(f"edge {edge_id} directly depends on its output")
        if status not in EDGE_STATUSES:
            raise ValidationError(f"edge {edge_id} has invalid status: {status!r}")
        if not isinstance(edge.get("acceptance"), str) or not edge["acceptance"].strip():
            raise ValidationError(f"edge {edge_id} has no acceptance contract")
        if "attribution" in edge:
            validate_attribution(edge["attribution"], f"edge {edge_id}")
        owner = edge.get("owner")
        if status == "active" and (not isinstance(owner, str) or not owner.strip()):
            raise ValidationError(f"active edge {edge_id} has no owner")
        if status in {"unclaimed", "earned", "retired"} and owner is not None:
            raise ValidationError(f"edge {edge_id} status {status} must not have an owner")
        if status == "retired" and not str(edge.get("retired_reason", "")).strip():
            raise ValidationError(f"retired edge {edge_id} has no retired_reason")
        if "exhaustion" in edge:
            if status != "retired":
                raise ValidationError(
                    f"non-retired edge {edge_id} may not carry exhaustion"
                )
            validate_exhaustion(
                edge["exhaustion"],
                f"edge {edge_id}",
                scope="edge-routes",
                coverage_field="covered_route_ids",
            )
        workspace = edge.get("workspace")
        if not isinstance(workspace, str) or not workspace.strip():
            raise ValidationError(f"edge {edge_id} has no workspace")
        workspace_path = PurePosixPath(workspace)
        if (
            "\\" in workspace
            or workspace_path.is_absolute()
            or ".." in workspace_path.parts
            or workspace != workspace_path.as_posix()
        ):
            raise ValidationError(
                f"edge {edge_id} workspace must be a normalized project-relative path"
            )
        if status != "retired":
            previous_edge = live_workspaces.get(workspace)
            if previous_edge is not None:
                raise ValidationError(
                    f"live edges {previous_edge} and {edge_id} share workspace {workspace}"
                )
            live_workspaces[workspace] = edge_id
        if status == "active":
            assert isinstance(owner, str)
            previous_edge = active_owners.get(owner)
            if previous_edge is not None:
                raise ValidationError(
                    f"owner {owner} has multiple active edges: {previous_edge}, {edge_id}"
                )
            active_owners[owner] = edge_id
        taint = edge.get("taint", [])
        if not isinstance(taint, list) or not all(
            isinstance(value, str) and value for value in taint
        ):
            raise ValidationError(f"edge {edge_id}.taint must be a string array")
        if taint != sorted(set(taint)):
            raise ValidationError(f"edge {edge_id}.taint must be sorted and unique")
        for source in inputs:
            adjacency[source].add(output)
            incoming[output] += 1
            if status != "retired":
                live_consumers[source].append(edge_id)

    # Claim-level acyclicity is intentionally stricter than edge-order checks.
    colours: dict[str, int] = {claim_id: 0 for claim_id in claims}

    def visit(claim_id: str) -> None:
        colours[claim_id] = 1
        for successor in adjacency[claim_id]:
            if colours[successor] == 1:
                raise ValidationError(
                    f"claim graph contains a directed cycle through {successor}"
                )
            if colours[successor] == 0:
                visit(successor)
        colours[claim_id] = 2

    for claim_id in claims:
        if colours[claim_id] == 0:
            visit(claim_id)

    if incoming[target] == 0:
        raise ValidationError("target claim has no incoming proof edge")
    for edge_id, edge in edges.items():
        if (
            edge["status"] == "earned"
            and edge["output"] != target
            and not live_consumers[edge["output"]]
        ):
            raise ValidationError(
                f"earned intermediate edge {edge_id} has no live downstream consumer"
            )


def claim_index(graph: dict[str, Any]) -> dict[str, dict[str, Any]]:
    return _ids(graph["claims"], "claim")


def edge_index(graph: dict[str, Any]) -> dict[str, dict[str, Any]]:
    return _ids(graph["edges"], "edge")


def reachable_claims(graph: dict[str, Any]) -> set[str]:
    reachable = set(graph["root_claim_ids"])
    changed = True
    while changed:
        changed = False
        for edge in graph["edges"]:
            if edge["status"] != "earned":
                continue
            if set(edge["inputs"]).issubset(reachable) and edge["output"] not in reachable:
                reachable.add(edge["output"])
                changed = True
    return reachable


def frontier_edges(graph: dict[str, Any]) -> list[dict[str, Any]]:
    reachable = reachable_claims(graph)
    return [
        edge
        for edge in graph["edges"]
        if edge["status"] not in {"earned", "retired"}
        and set(edge["inputs"]).issubset(reachable)
    ]


def minimal_open_paths(graph: dict[str, Any]) -> list[list[str]]:
    """Return edge-id paths to the target, stopping at earned/root claims.

    This is a scheduling view, not proof evidence. Shared subclaims can produce
    several paths; callers should treat the result as an informative frontier.
    """

    incoming: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for edge in graph["edges"]:
        if edge["status"] != "retired":
            incoming[edge["output"]].append(edge)
    reachable = reachable_claims(graph)
    edge_status = {edge["id"]: edge["status"] for edge in graph["edges"]}
    lifecycle_priority = {
        "active": 0,
        "candidate": 1,
        "unclaimed": 2,
        "earned": 3,
        "retired": 4,
    }

    def scheduling_key(path: list[str]) -> tuple[Any, ...]:
        priorities = tuple(
            sorted(lifecycle_priority.get(edge_status[edge_id], 9) for edge_id in path)
        )
        return (
            priorities,
            len(path),
            tuple(path),
        )

    def walk(claim_id: str, seen: frozenset[str]) -> list[list[str]]:
        if claim_id in reachable:
            return [[]]
        if claim_id in seen:
            return []
        paths: list[list[str]] = []
        for edge in incoming.get(claim_id, []):
            pieces = [walk(parent, seen | {claim_id}) for parent in edge["inputs"]]
            if any(not piece for piece in pieces):
                continue
            # A compact route chooses the shortest route for each parent. On a
            # tie, prefer the explicitly active lifecycle over an unclaimed
            # alternative; graph file order must not silently choose the
            # reported mathematical frontier.
            combined: list[str] = []
            for piece in pieces:
                chosen = min(piece, key=scheduling_key)
                combined.extend(chosen)
            paths.append([*combined, edge["id"]])
        return paths

    unique: dict[tuple[str, ...], list[str]] = {}
    for path in walk(graph["target_claim_id"], frozenset()):
        key = tuple(dict.fromkeys(path))
        unique[key] = list(key)
    return sorted(unique.values(), key=scheduling_key)


@dataclass(frozen=True)
class GraphStatus:
    reachable: set[str]
    frontier: list[dict[str, Any]]
    target_closed: bool


def graph_status(graph: dict[str, Any]) -> GraphStatus:
    reachable = reachable_claims(graph)
    return GraphStatus(
        reachable=reachable,
        frontier=frontier_edges(graph),
        target_closed=graph["target_claim_id"] in reachable,
    )
