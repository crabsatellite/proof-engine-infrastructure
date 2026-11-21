from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from .errors import ValidationError
from .model import claim_index, edge_index


EDGE_ROLES = {
    "open-producer",
    "local-deduction",
    "consumer-bridge",
    "finite-bridge",
    "alternative",
    "supporting",
    "historical",
}
EDGE_RELATIONS = {
    "minimal-equivalent",
    "equivalent",
    "strictly-stronger",
    "strictly-weaker",
    "incomparable",
    "supporting",
    "historical",
}
EVIDENCE_TIERS = {"open", "kernel", "reference", "certificate", "prose"}
FOUNDATION_KINDS = {"kernel", "reference"}
ROUTE_RELATIONS = {
    "primary-minimal",
    "equivalent",
    "strictly-stronger",
    "independent",
    "supporting",
    "branch-local-negative",
    "historical",
}
REWIRE_RELATIONS = {
    "exact",
    "equivalent",
    "stronger-to-weaker",
    "incomparable",
    "forbidden",
}
REWIRE_STATUSES = {"kernel-proved", "reference-gated", "open", "forbidden"}


@dataclass(frozen=True)
class ResearchBaseSummary:
    foundations: int
    edge_classes: int
    route_classes: int
    rewires: int
    primary_edge_id: str
    primary_route_id: str
    machine_check_ids: tuple[str, ...]


def _objects(payload: dict[str, Any], field: str) -> list[dict[str, Any]]:
    values = payload.get(field)
    if not isinstance(values, list) or not all(isinstance(item, dict) for item in values):
        raise ValidationError(f"research-base {field} must be an object array")
    return values


def _ids(values: list[dict[str, Any]], field: str, label: str) -> dict[str, dict[str, Any]]:
    result: dict[str, dict[str, Any]] = {}
    for item in values:
        value = item.get(field)
        if not isinstance(value, str) or not value:
            raise ValidationError(f"research-base {label} has no {field}")
        if value in result:
            raise ValidationError(f"duplicate research-base {label} {value}")
        result[value] = item
    return result


def _string(item: dict[str, Any], field: str, label: str) -> str:
    value = item.get(field)
    if not isinstance(value, str) or not value.strip():
        raise ValidationError(f"{label}.{field} must be nonempty")
    return value


def _string_ids(item: dict[str, Any], field: str, label: str) -> list[str]:
    values = item.get(field, [])
    if (
        not isinstance(values, list)
        or not all(isinstance(value, str) and value for value in values)
        or values != sorted(set(values))
    ):
        raise ValidationError(f"{label}.{field} must be a sorted unique string array")
    return values


def _formalization_checks(
    item: dict[str, Any],
    *,
    label: str,
    checks: dict[str, dict[str, Any]],
) -> list[str]:
    check_ids = _string_ids(item, "check_ids", label)
    if not check_ids:
        raise ValidationError(f"{label} has no formalization check")
    for check_id in check_ids:
        check = checks.get(check_id)
        if check is None:
            raise ValidationError(f"{label} references unknown check {check_id}")
        if check.get("kind") != "formalization":
            raise ValidationError(f"{label} check {check_id} is not formalization")
    return check_ids


def validate_research_base(
    payload: Any,
    *,
    project_id: str,
    graph: dict[str, Any],
    references: dict[str, dict[str, Any]],
    checks: dict[str, dict[str, Any]],
    routes: dict[str, dict[str, Any]],
    allowed_reference_kinds: set[str],
) -> ResearchBaseSummary:
    if not isinstance(payload, dict) or payload.get("schema_version") != 1:
        raise ValidationError("research-base schema_version must be 1")
    if payload.get("project_id") != project_id:
        raise ValidationError("research-base project_id disagrees with config")

    claims = claim_index(graph)
    edges = edge_index(graph)
    primary = payload.get("primary_frontier")
    if not isinstance(primary, dict):
        raise ValidationError("research-base primary_frontier must be an object")
    primary_edge_id = _string(primary, "edge_id", "research-base primary_frontier")
    primary_route_id = _string(primary, "route_id", "research-base primary_frontier")
    primary_claim_id = _string(primary, "claim_id", "research-base primary_frontier")
    if primary_edge_id not in edges or edges[primary_edge_id].get("status") != "active":
        raise ValidationError("research-base primary edge must be the active graph edge")
    if primary_route_id not in routes or routes[primary_route_id].get("status") != "active":
        raise ValidationError("research-base primary route must be active")
    if routes[primary_route_id].get("edge_id") != primary_edge_id:
        raise ValidationError("research-base primary route belongs to another edge")
    if primary_claim_id not in claims or edges[primary_edge_id].get("output") != primary_claim_id:
        raise ValidationError("research-base primary claim must be the primary edge output")
    if primary.get("relation") != "minimal-equivalent" or primary.get("status") != "open":
        raise ValidationError("research-base primary frontier must be open minimal-equivalent")
    _string(primary, "statement", "research-base primary_frontier")
    machine_check_ids: set[str] = set()

    foundations = _objects(payload, "foundations")
    foundation_rows = _ids(foundations, "claim_id", "foundation")
    root_ids = set(graph["root_claim_ids"])
    if set(foundation_rows) != root_ids:
        missing = sorted(root_ids - set(foundation_rows))
        extra = sorted(set(foundation_rows) - root_ids)
        raise ValidationError(
            f"research-base foundation coverage mismatch: missing={missing}, extra={extra}"
        )
    for claim_id, item in foundation_rows.items():
        label = f"research-base foundation {claim_id}"
        _string(item, "statement", label)
        evidence_kind = item.get("evidence_kind")
        if evidence_kind not in FOUNDATION_KINDS:
            raise ValidationError(f"{label}.evidence_kind must be kernel or reference")
        reference_ids = _string_ids(item, "reference_ids", label)
        check_ids = _string_ids(item, "check_ids", label)
        if evidence_kind == "kernel":
            if reference_ids:
                raise ValidationError(f"{label} kernel foundation may not use references")
            machine_check_ids.update(
                _formalization_checks(item, label=label, checks=checks)
            )
        else:
            if check_ids:
                raise ValidationError(f"{label} reference foundation may not use local checks")
            if not reference_ids:
                raise ValidationError(f"{label} has no exact reference")
            for reference_id in reference_ids:
                reference = references.get(reference_id)
                if reference is None:
                    raise ValidationError(f"{label} references unknown source {reference_id}")
                if reference.get("kind") not in allowed_reference_kinds:
                    raise ValidationError(
                        f"{label} reference {reference_id} is not admitted as an exact external input"
                    )

    edge_classes = _objects(payload, "edge_classes")
    edge_rows = _ids(edge_classes, "edge_id", "edge class")
    if set(edge_rows) != set(edges):
        missing = sorted(set(edges) - set(edge_rows))
        extra = sorted(set(edge_rows) - set(edges))
        raise ValidationError(
            f"research-base edge coverage mismatch: missing={missing}, extra={extra}"
        )
    for edge_id, item in edge_rows.items():
        edge = edges[edge_id]
        label = f"research-base edge {edge_id}"
        _string(item, "statement", label)
        role = item.get("role")
        relation = item.get("relation_to_primary")
        tier = item.get("evidence_tier")
        positive_credit = item.get("positive_credit")
        if role not in EDGE_ROLES:
            raise ValidationError(f"{label} has invalid role")
        if relation not in EDGE_RELATIONS:
            raise ValidationError(f"{label} has invalid relation_to_primary")
        if tier not in EVIDENCE_TIERS:
            raise ValidationError(f"{label} has invalid evidence_tier")
        if not isinstance(positive_credit, bool):
            raise ValidationError(f"{label}.positive_credit must be boolean")
        if edge_id == primary_edge_id:
            if relation != "minimal-equivalent" or role != "open-producer":
                raise ValidationError("research-base primary edge must be the minimal open producer")
            if tier != "open" or positive_credit:
                raise ValidationError("research-base primary open producer may not claim proof credit")
        if relation == "strictly-stronger" and edge_id == primary_edge_id:
            raise ValidationError("a strictly stronger edge may not be the primary frontier")
        status = edge.get("status")
        declared_checks = _string_ids(item, "check_ids", label)
        if tier == "kernel":
            formalization_ids = _formalization_checks(item, label=label, checks=checks)
            machine_check_ids.update(formalization_ids)
            edge_check_ids = set(edge.get("evidence", {}).get("checks", []))
            if not set(formalization_ids).issubset(edge_check_ids):
                raise ValidationError(f"{label} kernel checks are not consumed by the graph edge")
        elif declared_checks:
            raise ValidationError(f"{label} non-kernel tier may not declare machine checks")
        if status == "earned":
            if tier != "kernel" or positive_credit is not True:
                raise ValidationError(f"{label} earned edge lacks kernel positive credit")
        elif positive_credit:
            raise ValidationError(f"{label} claims positive credit before the edge is earned")
        if status == "candidate" and tier != "kernel":
            raise ValidationError(f"{label} candidate edge must already have kernel evidence")

    route_classes = _objects(payload, "route_classes")
    class_rows = _ids(route_classes, "id", "route class")
    covered_routes: dict[str, str] = {}
    for class_id, item in class_rows.items():
        label = f"research-base route class {class_id}"
        relation = item.get("relation_to_primary")
        if relation not in ROUTE_RELATIONS:
            raise ValidationError(f"{label} has invalid relation_to_primary")
        _string(item, "statement", label)
        route_ids = _string_ids(item, "route_ids", label)
        if not route_ids:
            raise ValidationError(f"{label} is empty")
        for route_id in route_ids:
            if route_id not in routes:
                raise ValidationError(f"{label} references unknown route {route_id}")
            if route_id in covered_routes:
                raise ValidationError(
                    f"research-base route {route_id} appears in both {covered_routes[route_id]} and {class_id}"
                )
            covered_routes[route_id] = class_id
        if relation == "primary-minimal" and route_ids != [primary_route_id]:
            raise ValidationError("research-base primary-minimal class must contain only the primary route")
        if relation == "strictly-stronger" and primary_route_id in route_ids:
            raise ValidationError("research-base primary route may not be classified strictly stronger")
    if set(covered_routes) != set(routes):
        missing = sorted(set(routes) - set(covered_routes))
        extra = sorted(set(covered_routes) - set(routes))
        raise ValidationError(
            f"research-base route coverage mismatch: missing={missing}, extra={extra}"
        )

    rewires = _objects(payload, "rewires")
    rewire_rows = _ids(rewires, "id", "rewire")
    for rewire_id, item in rewire_rows.items():
        label = f"research-base rewire {rewire_id}"
        _string(item, "statement", label)
        source = _string(item, "from_claim_id", label)
        target = _string(item, "to_claim_id", label)
        if source not in claims or target not in claims:
            raise ValidationError(f"{label} references an unknown claim")
        relation = item.get("relation")
        status = item.get("status")
        if relation not in REWIRE_RELATIONS or status not in REWIRE_STATUSES:
            raise ValidationError(f"{label} has invalid relation or status")
        reference_ids = _string_ids(item, "reference_ids", label)
        check_ids = _string_ids(item, "check_ids", label)
        if status == "kernel-proved":
            if reference_ids:
                raise ValidationError(f"{label} kernel rewire may not substitute a reference")
            machine_check_ids.update(
                _formalization_checks(item, label=label, checks=checks)
            )
        elif status == "reference-gated":
            if check_ids or not reference_ids:
                raise ValidationError(f"{label} reference rewire needs only exact external references")
            for reference_id in reference_ids:
                reference = references.get(reference_id)
                if reference is None or reference.get("kind") not in allowed_reference_kinds:
                    raise ValidationError(f"{label} uses a non-admitted reference {reference_id}")
        elif check_ids or reference_ids:
            raise ValidationError(f"{label} open/forbidden rewire may not claim evidence")

    return ResearchBaseSummary(
        foundations=len(foundations),
        edge_classes=len(edge_classes),
        route_classes=len(route_classes),
        rewires=len(rewires),
        primary_edge_id=primary_edge_id,
        primary_route_id=primary_route_id,
        machine_check_ids=tuple(sorted(machine_check_ids)),
    )
