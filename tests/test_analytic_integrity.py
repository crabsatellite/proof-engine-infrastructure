from __future__ import annotations

import copy
import sys
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "src"))

from proof_engine.errors import ValidationError
from proof_engine.gates import (
    _analytic_integrity_policy,
    _analytic_referenced_check_ids,
    _validate_minimum_target_binding,
    _validate_analytic_integrity_manifest,
)


class AnalyticIntegrityManifestTests(unittest.TestCase):
    def setUp(self) -> None:
        ids = {
            "DEF-OBJECT-IN",
            "DEF-OBJECT-OUT",
            "DEF-NORMALIZER",
            "DEF-PARAM-LEVEL",
            "DEF-PARAM-FACTOR",
            "DEF-PRINCIPAL",
            "DEF-TARGET-IN",
            "DEF-TARGET-OUT",
            "DEF-STRENGTH",
            "DEF-NORMALIZER-RELATION",
            "DEF-NORMALIZER-ERROR",
            "DEF-CAP",
            "DEF-ERROR-INVENTORY",
            "DEF-ERROR-TERM",
            "DEF-ERROR-ABSORPTION",
            "DEF-ASSUMPTION-INVENTORY",
            "DEF-ASSUMPTION-OBLIGATION",
            "DEF-ASSUMPTION-DISCHARGE",
            "DEF-PREDICATE-DIFFERENCE",
        }
        self.definitions = {definition_id: {"id": definition_id} for definition_id in ids}
        self.checks = {
            "CHECK-PRINCIPAL": {
                "analytic_output_definition_ids": ["DEF-PRINCIPAL"]
            },
            "CHECK-STRENGTH": {"analytic_output_definition_ids": []},
            "CHECK-NORMALIZER": {"analytic_output_definition_ids": []},
            "CHECK-PRODUCER": {
                "analytic_output_definition_ids": ["DEF-CAP", "DEF-PRINCIPAL"]
            },
            "CHECK-ERROR-INVENTORY": {
                "analytic_output_definition_ids": ["DEF-ERROR-INVENTORY"]
            },
            "CHECK-ERROR-PRODUCER": {
                "analytic_output_definition_ids": ["DEF-ERROR-TERM"]
            },
            "CHECK-ERROR-ABSORPTION": {
                "analytic_output_definition_ids": ["DEF-ERROR-ABSORPTION"]
            },
            "CHECK-ASSUMPTION-INVENTORY": {
                "analytic_output_definition_ids": ["DEF-ASSUMPTION-INVENTORY"]
            },
            "CHECK-ASSUMPTION-DISCHARGE": {
                "analytic_output_definition_ids": ["DEF-ASSUMPTION-DISCHARGE"]
            },
            "CHECK-PREDICATE-DIFFERENCE": {
                "analytic_output_definition_ids": ["DEF-PREDICATE-DIFFERENCE"]
            },
        }
        self.route = {"id": "ROUTE-A", "status": "active"}
        self.manifest = {
            "schema_version": 1,
            "route_id": "ROUTE-A",
            "object_definition_ids": ["DEF-OBJECT-IN", "DEF-OBJECT-OUT"],
            "normalizer_definition_ids": ["DEF-NORMALIZER"],
            "auxiliary_check_ids": ["CHECK-STRENGTH"],
            "parameter_roles": [
                {
                    "symbol": "delta_f",
                    "role": "factorization-margin",
                    "definition_id": "DEF-PARAM-FACTOR",
                },
                {
                    "symbol": "epsilon_L",
                    "role": "level-erosion",
                    "definition_id": "DEF-PARAM-LEVEL",
                },
            ],
            "principal_transition": {
                "source_object_definition_ids": ["DEF-OBJECT-IN"],
                "target_object_definition_ids": ["DEF-OBJECT-OUT"],
                "mode": "recomputed",
                "normalization_definition_id": "DEF-PRINCIPAL",
                "normalization_check_ids": ["CHECK-PRINCIPAL"],
            },
            "strength_transition": {
                "input_target_definition_id": "DEF-TARGET-IN",
                "output_target_definition_id": "DEF-TARGET-OUT",
                "mode": "weakened",
                "transport_definition_id": "DEF-STRENGTH",
                "transport_check_ids": ["CHECK-STRENGTH"],
            },
            "normalizer_relation": {
                "mode": "asymptotic-with-error",
                "relation_definition_id": "DEF-NORMALIZER-RELATION",
                "error_definition_id": "DEF-NORMALIZER-ERROR",
                "relation_check_ids": ["CHECK-NORMALIZER"],
            },
            "analytic_cap": {
                "cap_definition_id": "DEF-CAP",
                "producer_kind": "conditional-consumer",
                "producer_check_ids": [],
            },
            "error_ledger": {
                "inventory_definition_id": "DEF-ERROR-INVENTORY",
                "inventory_check_ids": ["CHECK-ERROR-INVENTORY"],
                "terms": [],
            },
        }

    def validate(
        self,
        manifest: dict | None = None,
        route: dict | None = None,
        *,
        require_predicate_transitions: bool = False,
        require_scoped_output_evidence: bool = False,
        require_bilateral_predicate_transitions: bool = False,
    ) -> None:
        _validate_analytic_integrity_manifest(
            route_id="ROUTE-A",
            route=route or self.route,
            manifest=manifest or self.manifest,
            definitions=self.definitions,
            checks=self.checks,
            require_predicate_transitions=require_predicate_transitions,
            require_scoped_output_evidence=require_scoped_output_evidence,
            require_bilateral_predicate_transitions=(
                require_bilateral_predicate_transitions
            ),
        )

    def test_predicate_enlargement_requires_explicit_principal_difference(self) -> None:
        with self.assertRaisesRegex(ValidationError, "predicate_transitions"):
            self.validate(require_predicate_transitions=True)

        manifest = copy.deepcopy(self.manifest)
        manifest["predicate_transitions"] = [
            {
                "id": "PREDICATE-LOCAL-ENLARGEMENT",
                "mode": "enlarged",
                "actual_predicate_definition_ids": ["DEF-OBJECT-IN"],
                "principal_predicate_definition_ids": ["DEF-OBJECT-OUT"],
                "evidence_check_ids": ["CHECK-PREDICATE-DIFFERENCE"],
            }
        ]
        with self.assertRaisesRegex(
            ValidationError, "principal_difference_definition_id"
        ):
            self.validate(manifest, require_predicate_transitions=True)

        transition = manifest["predicate_transitions"][0]
        transition["principal_difference_definition_id"] = "DEF-PREDICATE-DIFFERENCE"
        transition["principal_difference_status"] = "open"
        self.validate(manifest, require_predicate_transitions=True)

        transition["principal_difference_status"] = "proved"
        self.validate(manifest, require_predicate_transitions=True)

        with self.assertRaisesRegex(ValidationError, "full-producer evidence"):
            self.validate(
                manifest,
                require_predicate_transitions=True,
                require_scoped_output_evidence=True,
            )
        self.checks["CHECK-PREDICATE-DIFFERENCE"][
            "analytic_output_evidence_scope"
        ] = "support-only"
        with self.assertRaisesRegex(ValidationError, "full-producer evidence"):
            self.validate(
                manifest,
                require_predicate_transitions=True,
                require_scoped_output_evidence=True,
            )
        self.checks["CHECK-PREDICATE-DIFFERENCE"][
            "analytic_output_evidence_scope"
        ] = "full-producer"
        self.validate(
            manifest,
            require_predicate_transitions=True,
            require_scoped_output_evidence=True,
        )

        candidate = {"id": "ROUTE-A", "status": "candidate"}
        transition["principal_difference_status"] = "open"
        with self.assertRaisesRegex(ValidationError, "open principal difference"):
            self.validate(
                manifest,
                candidate,
                require_predicate_transitions=True,
            )

    def test_active_route_may_name_conditional_consumer_but_keeps_full_ledger(self) -> None:
        self.validate()

    def test_bilateral_predicate_ledger_pairs_both_centered_endpoints(self) -> None:
        manifest = copy.deepcopy(self.manifest)
        transition = {
            "id": "PREDICATE-BILATERAL-ENLARGEMENT",
            "mode": "enlarged",
            "source_actual_predicate_definition_ids": ["DEF-OBJECT-IN"],
            "source_principal_predicate_definition_ids": ["DEF-OBJECT-IN"],
            "target_actual_predicate_definition_ids": ["DEF-OBJECT-OUT"],
            "target_principal_predicate_definition_ids": ["DEF-OBJECT-OUT"],
            "principal_difference_definition_id": "DEF-PREDICATE-DIFFERENCE",
            "principal_difference_status": "proved",
            "evidence_check_ids": ["CHECK-PREDICATE-DIFFERENCE"],
        }
        manifest["predicate_transitions"] = [transition]
        self.checks["CHECK-PREDICATE-DIFFERENCE"][
            "analytic_output_evidence_scope"
        ] = "full-producer"
        self.validate(
            manifest,
            require_predicate_transitions=True,
            require_scoped_output_evidence=True,
            require_bilateral_predicate_transitions=True,
        )

        transition["target_principal_predicate_definition_ids"] = [
            "DEF-OBJECT-IN"
        ]
        with self.assertRaisesRegex(
            ValidationError, "target actual/principal predicates are not paired"
        ):
            self.validate(
                manifest,
                require_predicate_transitions=True,
                require_scoped_output_evidence=True,
                require_bilateral_predicate_transitions=True,
            )

    def test_manifest_check_collector_includes_every_analytic_ledger_owner(self) -> None:
        manifest = copy.deepcopy(self.manifest)
        manifest["analytic_cap"] = {
            "cap_definition_id": "DEF-CAP",
            "producer_kind": "premise-free",
            "producer_check_ids": ["CHECK-PRODUCER"],
        }
        manifest["assumption_ledger"] = {
            "inventory_definition_id": "DEF-ASSUMPTION-INVENTORY",
            "inventory_check_ids": ["CHECK-ASSUMPTION-INVENTORY"],
            "terms": [
                {
                    "obligation_definition_id": "DEF-ASSUMPTION-OBLIGATION",
                    "status": "discharged",
                    "discharge_definition_id": "DEF-ASSUMPTION-DISCHARGE",
                    "discharge_check_ids": ["CHECK-ASSUMPTION-DISCHARGE"],
                }
            ],
        }
        self.assertEqual(
            _analytic_referenced_check_ids(manifest),
            {
                "CHECK-ASSUMPTION-DISCHARGE",
                "CHECK-ASSUMPTION-INVENTORY",
                "CHECK-ERROR-INVENTORY",
                "CHECK-NORMALIZER",
                "CHECK-PRINCIPAL",
                "CHECK-PRODUCER",
                "CHECK-STRENGTH",
            },
        )

    def test_changed_object_cannot_claim_preserved_principal(self) -> None:
        manifest = copy.deepcopy(self.manifest)
        manifest["principal_transition"]["mode"] = "preserved"
        with self.assertRaisesRegex(ValidationError, "changes the analytic object"):
            self.validate(manifest)

    def test_parameter_symbol_cannot_be_reused_across_roles(self) -> None:
        manifest = copy.deepcopy(self.manifest)
        manifest["parameter_roles"][1]["symbol"] = "delta_f"
        with self.assertRaisesRegex(ValidationError, "reuses parameter symbol"):
            self.validate(manifest)

    def test_asymptotic_normalizer_requires_named_error(self) -> None:
        manifest = copy.deepcopy(self.manifest)
        manifest["normalizer_relation"].pop("error_definition_id")
        with self.assertRaisesRegex(ValidationError, "error_definition_id"):
            self.validate(manifest)

    def test_candidate_route_rejects_conditional_consumer(self) -> None:
        route = {"id": "ROUTE-A", "status": "candidate"}
        with self.assertRaisesRegex(ValidationError, "conditional analytic consumer"):
            self.validate(route=route)

    def test_producer_check_must_declare_cap_output(self) -> None:
        manifest = copy.deepcopy(self.manifest)
        manifest["analytic_cap"] = {
            "cap_definition_id": "DEF-CAP",
            "producer_kind": "premise-free",
            "producer_check_ids": ["CHECK-STRENGTH"],
        }
        manifest["assumption_ledger"] = {
            "inventory_definition_id": "DEF-ASSUMPTION-INVENTORY",
            "inventory_check_ids": ["CHECK-ASSUMPTION-INVENTORY"],
            "terms": [],
        }
        with self.assertRaisesRegex(ValidationError, "does not declare cap output"):
            self.validate(manifest)

    def test_error_inventory_check_must_declare_inventory_output(self) -> None:
        manifest = copy.deepcopy(self.manifest)
        manifest["error_ledger"]["inventory_check_ids"] = ["CHECK-STRENGTH"]
        with self.assertRaisesRegex(ValidationError, "does not declare output"):
            self.validate(manifest)

    def test_candidate_route_rejects_produced_but_unabsorbed_error(self) -> None:
        manifest = copy.deepcopy(self.manifest)
        manifest["analytic_cap"] = {
            "cap_definition_id": "DEF-CAP",
            "producer_kind": "premise-free",
            "producer_check_ids": ["CHECK-PRODUCER"],
        }
        manifest["assumption_ledger"] = {
            "inventory_definition_id": "DEF-ASSUMPTION-INVENTORY",
            "inventory_check_ids": ["CHECK-ASSUMPTION-INVENTORY"],
            "terms": [],
        }
        manifest["error_ledger"]["terms"] = [
            {
                "definition_id": "DEF-ERROR-TERM",
                "status": "produced",
                "producer_check_ids": ["CHECK-ERROR-PRODUCER"],
            }
        ]
        route = {"id": "ROUTE-A", "status": "candidate"}
        with self.assertRaisesRegex(ValidationError, "unabsorbed analytic error"):
            self.validate(manifest, route)

    def test_analytic_producer_requires_assumption_ledger(self) -> None:
        manifest = copy.deepcopy(self.manifest)
        manifest["analytic_cap"] = {
            "cap_definition_id": "DEF-CAP",
            "producer_kind": "premise-free",
            "producer_check_ids": ["CHECK-PRODUCER"],
        }
        with self.assertRaisesRegex(ValidationError, "assumption_ledger is required"):
            self.validate(manifest)

    def test_candidate_route_rejects_literature_translation_income(self) -> None:
        manifest = copy.deepcopy(self.manifest)
        manifest["analytic_cap"] = {
            "cap_definition_id": "DEF-CAP",
            "producer_kind": "literature-translation",
            "producer_check_ids": ["CHECK-PRODUCER"],
        }
        manifest["assumption_ledger"] = {
            "inventory_definition_id": "DEF-ASSUMPTION-INVENTORY",
            "inventory_check_ids": ["CHECK-ASSUMPTION-INVENTORY"],
            "terms": [],
        }
        route = {"id": "ROUTE-A", "status": "candidate"}
        with self.assertRaisesRegex(ValidationError, "premise-free producer"):
            self.validate(manifest, route)

    def test_candidate_route_rejects_reference_gated_assumption(self) -> None:
        manifest = copy.deepcopy(self.manifest)
        manifest["analytic_cap"] = {
            "cap_definition_id": "DEF-CAP",
            "producer_kind": "premise-free",
            "producer_check_ids": ["CHECK-PRODUCER"],
        }
        manifest["assumption_ledger"] = {
            "inventory_definition_id": "DEF-ASSUMPTION-INVENTORY",
            "inventory_check_ids": ["CHECK-ASSUMPTION-INVENTORY"],
            "terms": [
                {
                    "obligation_definition_id": "DEF-ASSUMPTION-OBLIGATION",
                    "status": "reference-gated",
                }
            ],
        }
        route = {"id": "ROUTE-A", "status": "candidate"}
        with self.assertRaisesRegex(ValidationError, "reference-gated"):
            self.validate(manifest, route)

    def test_discharged_assumption_requires_checked_discharge_output(self) -> None:
        manifest = copy.deepcopy(self.manifest)
        manifest["analytic_cap"] = {
            "cap_definition_id": "DEF-CAP",
            "producer_kind": "premise-free",
            "producer_check_ids": ["CHECK-PRODUCER"],
        }
        manifest["assumption_ledger"] = {
            "inventory_definition_id": "DEF-ASSUMPTION-INVENTORY",
            "inventory_check_ids": ["CHECK-ASSUMPTION-INVENTORY"],
            "terms": [
                {
                    "obligation_definition_id": "DEF-ASSUMPTION-OBLIGATION",
                    "status": "discharged",
                    "discharge_definition_id": "DEF-ASSUMPTION-DISCHARGE",
                    "discharge_check_ids": ["CHECK-STRENGTH"],
                }
            ],
        }
        with self.assertRaisesRegex(ValidationError, "does not declare output"):
            self.validate(manifest)

    def test_absorbed_error_requires_checked_absorption_output(self) -> None:
        manifest = copy.deepcopy(self.manifest)
        manifest["error_ledger"]["terms"] = [
            {
                "definition_id": "DEF-ERROR-TERM",
                "status": "absorbed",
                "producer_check_ids": ["CHECK-ERROR-PRODUCER"],
                "absorption_definition_id": "DEF-ERROR-ABSORPTION",
                "absorption_check_ids": ["CHECK-STRENGTH"],
            }
        ]
        with self.assertRaisesRegex(ValidationError, "does not declare output"):
            self.validate(manifest)

    def test_minimum_target_binding_rejects_stronger_child_drift(self) -> None:
        binding = {
            "edge_id": "EDGE-A",
            "cap_definition_id": "DEF-TARGET-OUT",
            "forbidden_definition_ids": ["DEF-OBJECT-OUT"],
        }
        manifest = copy.deepcopy(self.manifest)
        manifest["analytic_cap"]["cap_definition_id"] = "DEF-TARGET-OUT"
        _validate_minimum_target_binding(
            route_id="ROUTE-A",
            route={"id": "ROUTE-A", "edge_id": "EDGE-A", "status": "active"},
            manifest=manifest,
            binding={**binding, "forbidden_definition_ids": []},
        )

        manifest["analytic_cap"]["cap_definition_id"] = "DEF-CAP"
        with self.assertRaisesRegex(ValidationError, "canonical cap"):
            _validate_minimum_target_binding(
                route_id="ROUTE-A",
                route={"id": "ROUTE-A", "edge_id": "EDGE-A"},
                manifest=manifest,
                binding=binding,
            )

        manifest["analytic_cap"]["cap_definition_id"] = "DEF-TARGET-OUT"
        manifest["strength_transition"]["output_target_definition_id"] = "DEF-CAP"
        with self.assertRaisesRegex(ValidationError, "strength output"):
            _validate_minimum_target_binding(
                route_id="ROUTE-A",
                route={"id": "ROUTE-A", "edge_id": "EDGE-A"},
                manifest=manifest,
                binding=binding,
            )

        manifest["strength_transition"]["output_target_definition_id"] = (
            "DEF-TARGET-OUT"
        )
        with self.assertRaisesRegex(ValidationError, "stronger-child"):
            _validate_minimum_target_binding(
                route_id="ROUTE-A",
                route={"id": "ROUTE-A", "edge_id": "EDGE-A"},
                manifest=manifest,
                binding=binding,
            )

    def test_minimum_target_policy_requires_sorted_unique_edges(self) -> None:
        raw = {
            "analytic_integrity_policy": {
                "mode": "enforce",
                "minimum_target_bindings": [
                    {
                        "edge_id": "EDGE-B",
                        "cap_definition_id": "DEF-B",
                        "forbidden_definition_ids": [],
                    },
                    {
                        "edge_id": "EDGE-A",
                        "cap_definition_id": "DEF-A",
                        "forbidden_definition_ids": [],
                    },
                ],
            }
        }
        with self.assertRaisesRegex(ValidationError, "sorted by unique edge_id"):
            _analytic_integrity_policy(raw)


if __name__ == "__main__":
    unittest.main()
