from __future__ import annotations

import sys
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "src"))

from proof_engine.definitions import _validate_definition_claim_guards
from proof_engine.errors import ValidationError


class DefinitionEvidenceScopeTests(unittest.TestCase):
    def setUp(self) -> None:
        self.definition_id = "DEF-FORMAL-PRODUCER"
        self.definitions = {
            self.definition_id: {
                "id": self.definition_id,
                "dependencies": [],
                "claim_guard": {
                    "mode": "implication",
                    "proof_status": "proved",
                    "nondegeneracy_conditions": [],
                    "degenerate_branches": [],
                    "adversarial_witnesses": [],
                    "verification_check_ids": ["CHECK-PRODUCER"],
                    "source_reference_ids": [],
                    "required_evidence_scope": "formal-full-producer",
                },
            }
        }
        self.checks = {
            "CHECK-PRODUCER": {
                "kind": "script",
                "analytic_output_definition_ids": [self.definition_id],
                "analytic_output_evidence_scope": "full-producer",
            }
        }

    def validate(self) -> None:
        _validate_definition_claim_guards(
            REPO,
            self.definitions,
            references={},
            checks=self.checks,
            require_output_bindings=True,
        )

    def test_script_cannot_satisfy_formal_full_producer_requirement(self) -> None:
        with self.assertRaisesRegex(
            ValidationError, "requires formalization full-producer"
        ):
            self.validate()

    def test_already_bound_scope_is_validated_during_provisional_import(self) -> None:
        with self.assertRaisesRegex(
            ValidationError, "requires formalization full-producer"
        ):
            _validate_definition_claim_guards(
                REPO,
                self.definitions,
                references={},
                checks=self.checks,
                require_output_bindings=False,
            )

    def test_unbound_proved_definition_remains_attachable_after_import(self) -> None:
        self.checks["CHECK-PRODUCER"]["analytic_output_definition_ids"] = []
        _validate_definition_claim_guards(
            REPO,
            self.definitions,
            references={},
            checks=self.checks,
            require_output_bindings=False,
        )

    def test_formalization_must_also_be_marked_full_producer(self) -> None:
        self.checks["CHECK-PRODUCER"]["kind"] = "formalization"
        self.checks["CHECK-PRODUCER"][
            "analytic_output_evidence_scope"
        ] = "support-only"
        with self.assertRaisesRegex(
            ValidationError, "requires formalization full-producer"
        ):
            self.validate()

        self.checks["CHECK-PRODUCER"][
            "analytic_output_evidence_scope"
        ] = "full-producer"
        self.validate()

    def test_auxiliary_check_need_not_claim_the_analytic_output(self) -> None:
        self.definitions[self.definition_id]["claim_guard"][
            "verification_check_ids"
        ] = ["CHECK-AUXILIARY", "CHECK-PRODUCER"]
        self.checks["CHECK-AUXILIARY"] = {
            "kind": "script",
            "analytic_output_definition_ids": [],
            "analytic_output_evidence_scope": "support-only",
        }
        self.checks["CHECK-PRODUCER"]["kind"] = "formalization"
        self.validate()

    def test_scope_check_must_output_this_definition(self) -> None:
        self.checks["CHECK-PRODUCER"]["kind"] = "formalization"
        self.checks["CHECK-PRODUCER"][
            "analytic_output_definition_ids"
        ] = ["DEF-SOME-OTHER-PRODUCER"]
        with self.assertRaisesRegex(
            ValidationError, "not an analytic output of any claim-guard check"
        ):
            self.validate()


if __name__ == "__main__":
    unittest.main()
