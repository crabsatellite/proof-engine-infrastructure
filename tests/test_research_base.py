from __future__ import annotations

from copy import deepcopy

import unittest

from proof_engine.errors import ValidationError
from proof_engine.research_base import validate_research_base


def _claim(claim_id: str, kind: str) -> dict:
    return {
        "id": claim_id,
        "kind": kind,
        "title": claim_id,
        "semantic_profile": {
            "object": claim_id,
            "scope": kind,
            "normalization": "exact",
        },
    }


def _edge(edge_id: str, source: str, target: str, status: str) -> dict:
    return {
        "id": edge_id,
        "title": edge_id,
        "inputs": [source],
        "output": target,
        "status": status,
        "owner": "owner" if status == "active" else None,
        "acceptance": "exact implication",
        "workspace": f"workspaces/{edge_id}",
        "taint": [],
        "evidence": {
            "references": [],
            "checks": ["CHECK-BRIDGE"] if status == "earned" else [],
            "bindings": [],
            "strengths": [],
            "scopes": [],
            "resources": [],
            "routes": [],
        },
    }


def _fixture() -> tuple[dict, dict, dict, dict, dict]:
    graph = {
        "schema_version": 1,
        "graph_id": "research-base-test",
        "target_claim_id": "CLAIM-TARGET",
        "root_claim_ids": ["CLAIM-ROOT"],
        "claims": [
            _claim("CLAIM-ROOT", "root"),
            _claim("CLAIM-OPEN", "intermediate"),
            _claim("CLAIM-TARGET", "target"),
        ],
        "edges": [
            _edge("EDGE-PRODUCER", "CLAIM-ROOT", "CLAIM-OPEN", "active"),
            _edge("EDGE-BRIDGE", "CLAIM-OPEN", "CLAIM-TARGET", "earned"),
        ],
    }
    references = {
        "REF-ROOT": {"id": "REF-ROOT", "kind": "literature-source-exact-admitted"}
    }
    checks = {
        "CHECK-BRIDGE": {"id": "CHECK-BRIDGE", "kind": "formalization"}
    }
    routes = {
        "ROUTE-PRIMARY": {
            "id": "ROUTE-PRIMARY",
            "edge_id": "EDGE-PRODUCER",
            "status": "active",
        },
        "ROUTE-BRIDGE": {
            "id": "ROUTE-BRIDGE",
            "edge_id": "EDGE-BRIDGE",
            "status": "earned",
        },
    }
    base = {
        "schema_version": 1,
        "project_id": "test-project",
        "primary_frontier": {
            "edge_id": "EDGE-PRODUCER",
            "route_id": "ROUTE-PRIMARY",
            "claim_id": "CLAIM-OPEN",
            "relation": "minimal-equivalent",
            "status": "open",
            "statement": "prove the exact minimal open claim",
        },
        "foundations": [
            {
                "claim_id": "CLAIM-ROOT",
                "evidence_kind": "reference",
                "reference_ids": ["REF-ROOT"],
                "check_ids": [],
                "statement": "exact external input",
            }
        ],
        "edge_classes": [
            {
                "edge_id": "EDGE-PRODUCER",
                "role": "open-producer",
                "relation_to_primary": "minimal-equivalent",
                "evidence_tier": "open",
                "positive_credit": False,
                "check_ids": [],
                "statement": "open producer",
            },
            {
                "edge_id": "EDGE-BRIDGE",
                "role": "consumer-bridge",
                "relation_to_primary": "supporting",
                "evidence_tier": "kernel",
                "positive_credit": True,
                "check_ids": ["CHECK-BRIDGE"],
                "statement": "kernel consumer",
            },
        ],
        "route_classes": [
            {
                "id": "CLASS-PRIMARY",
                "relation_to_primary": "primary-minimal",
                "route_ids": ["ROUTE-PRIMARY"],
                "statement": "minimal route",
            },
            {
                "id": "CLASS-SUPPORT",
                "relation_to_primary": "supporting",
                "route_ids": ["ROUTE-BRIDGE"],
                "statement": "proved bridge",
            },
        ],
        "rewires": [
            {
                "id": "REWIRE-BRIDGE",
                "from_claim_id": "CLAIM-OPEN",
                "to_claim_id": "CLAIM-TARGET",
                "relation": "exact",
                "status": "kernel-proved",
                "reference_ids": [],
                "check_ids": ["CHECK-BRIDGE"],
                "statement": "exact kernel bridge",
            }
        ],
    }
    return graph, references, checks, routes, base


def _validate(graph: dict, references: dict, checks: dict, routes: dict, base: dict):
    return validate_research_base(
        base,
        project_id="test-project",
        graph=graph,
        references=references,
        checks=checks,
        routes=routes,
        allowed_reference_kinds={"literature-source-exact-admitted"},
    )


class ResearchBaseTest(unittest.TestCase):
    def test_research_base_accepts_minimal_open_producer_and_kernel_bridge(self) -> None:
        graph, references, checks, routes, base = _fixture()
        summary = _validate(graph, references, checks, routes, base)
        self.assertEqual(summary.primary_edge_id, "EDGE-PRODUCER")
        self.assertEqual(summary.foundations, 1)
        self.assertEqual(summary.edge_classes, 2)

    def test_research_base_rejects_earned_certificate_only_edge(self) -> None:
        graph, references, checks, routes, base = _fixture()
        broken = deepcopy(base)
        broken["edge_classes"][1]["evidence_tier"] = "certificate"
        broken["edge_classes"][1]["positive_credit"] = True
        broken["edge_classes"][1]["check_ids"] = []
        with self.assertRaisesRegex(ValidationError, "earned edge lacks kernel positive credit"):
            _validate(graph, references, checks, routes, broken)

    def test_research_base_rejects_stronger_primary_route(self) -> None:
        graph, references, checks, routes, base = _fixture()
        broken = deepcopy(base)
        broken["edge_classes"][0]["relation_to_primary"] = "strictly-stronger"
        with self.assertRaisesRegex(ValidationError, "primary edge must be the minimal open producer"):
            _validate(graph, references, checks, routes, broken)

    def test_research_base_requires_complete_route_coverage(self) -> None:
        graph, references, checks, routes, base = _fixture()
        broken = deepcopy(base)
        broken["route_classes"] = broken["route_classes"][:1]
        with self.assertRaisesRegex(ValidationError, "route coverage mismatch"):
            _validate(graph, references, checks, routes, broken)
