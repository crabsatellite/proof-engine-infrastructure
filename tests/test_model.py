from __future__ import annotations

import sys
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "src"))

from proof_engine.errors import ValidationError
from proof_engine.model import minimal_open_paths, reachable_claims, validate_graph


def graph(status: str = "candidate") -> dict:
    return {
        "schema_version": 1,
        "graph_id": "g",
        "target_claim_id": "T",
        "root_claim_ids": ["R"],
        "claims": [
            {
                "id": "R",
                "title": "root",
                "kind": "root",
                "semantic_profile": {"object": "o", "scope": "root", "normalization": "n"},
            },
            {
                "id": "M",
                "title": "middle",
                "kind": "intermediate",
                "semantic_profile": {"object": "o", "scope": "middle", "normalization": "n"},
            },
            {
                "id": "T",
                "title": "target",
                "kind": "target",
                "semantic_profile": {"object": "o", "scope": "target", "normalization": "n"},
            },
        ],
        "edges": [
            {
                "id": "E1",
                "title": "first",
                "inputs": ["R"],
                "output": "M",
                "status": status,
                "owner": None,
                "acceptance": "exact middle",
                "workspace": ".proof-engine/workspaces/E1",
            },
            {
                "id": "E2",
                "title": "second",
                "inputs": ["M"],
                "output": "T",
                "status": "earned",
                "owner": None,
                "acceptance": "exact target",
                "workspace": ".proof-engine/workspaces/E2",
            },
        ],
    }


class ModelTest(unittest.TestCase):
    def test_candidate_contributes_no_reachability(self) -> None:
        value = graph("candidate")
        validate_graph(value)
        self.assertEqual(reachable_claims(value), {"R"})

    def test_earned_chain_closes_target(self) -> None:
        value = graph("earned")
        validate_graph(value)
        self.assertEqual(reachable_claims(value), {"R", "M", "T"})

    def test_cycle_is_rejected(self) -> None:
        value = graph("earned")
        value["edges"].append(
            {
                "id": "E3",
                "title": "cycle",
                "inputs": ["T"],
                "output": "M",
                "status": "unclaimed",
                "owner": None,
                "acceptance": "bad cycle",
                "workspace": ".proof-engine/workspaces/E3",
            }
        )
        with self.assertRaises(ValidationError):
            validate_graph(value)

    def test_live_workspaces_and_active_owners_are_exclusive(self) -> None:
        value = graph("active")
        value["edges"][0]["owner"] = "agent-1"
        value["edges"][1]["status"] = "active"
        value["edges"][1]["owner"] = "agent-1"
        with self.assertRaises(ValidationError):
            validate_graph(value)

        value["edges"][1]["owner"] = "agent-2"
        value["edges"][1]["workspace"] = value["edges"][0]["workspace"]
        with self.assertRaises(ValidationError):
            validate_graph(value)

    def test_earned_intermediate_requires_live_consumer(self) -> None:
        value = graph("earned")
        value["edges"][1]["status"] = "retired"
        value["edges"][1]["retired_reason"] = "route disproved"
        with self.assertRaises(ValidationError):
            validate_graph(value)

    def test_malformed_optional_attribution_is_rejected(self) -> None:
        value = graph("candidate")
        value["claims"][1]["attribution"] = {
            "statement_origin": "external-source",
            "proof_origin": "none",
        }
        with self.assertRaisesRegex(ValidationError, "attribution is missing keys"):
            validate_graph(value)

    def test_compact_frontier_prefers_active_route_over_equal_unclaimed_path(self) -> None:
        value = graph("active")
        value["edges"][0]["owner"] = "active-owner"
        value["edges"].insert(
            0,
            {
                "id": "E0",
                "title": "unclaimed alternative",
                "inputs": ["R"],
                "output": "M",
                "status": "unclaimed",
                "owner": None,
                "acceptance": "equal length alternative",
                "workspace": ".proof-engine/workspaces/E0",
            },
        )
        validate_graph(value)
        self.assertEqual(minimal_open_paths(value), [["E1", "E2"]])

    def test_compact_frontier_keeps_longer_active_route_over_shorter_unclaimed_route(self) -> None:
        value = graph("active")
        value["edges"][0]["owner"] = "active-owner"
        value["edges"].append(
            {
                "id": "A0",
                "title": "one-edge unclaimed alternative",
                "inputs": ["R"],
                "output": "T",
                "status": "unclaimed",
                "owner": None,
                "acceptance": "shorter but not active",
                "workspace": ".proof-engine/workspaces/A0",
            }
        )
        validate_graph(value)
        self.assertEqual(minimal_open_paths(value), [["E1", "E2"], ["A0"]])


if __name__ == "__main__":
    unittest.main()
