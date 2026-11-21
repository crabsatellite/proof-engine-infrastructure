from __future__ import annotations

import sys
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "src"))

from proof_engine.errors import ConflictError, ValidationError
from proof_engine.gates import _positive_edge_assertion_subject, check_project
from proof_engine.installer import install_project
from proof_engine.io import (
    atomic_write_json,
    load_json,
    sha256_bytes,
    sha256_file,
    sha256_json,
)
from proof_engine.model import edge_index, graph_status, reachable_claims
from proof_engine.paths import ProjectPaths
from proof_engine.status import build_status
from proof_engine.transition import apply, prepare


def write(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")


class EngineTest(unittest.TestCase):
    def setUp(self) -> None:
        self.temp = tempfile.TemporaryDirectory(prefix="proof-engine-test-")
        self.root = Path(self.temp.name)
        install_project(
            self.root,
            project_id="test-project",
            semantic_interface_mode="audit",
        )
        self.paths = ProjectPaths.discover(self.root)
        config = load_json(self.paths.config_path)
        config["policy"]["positive_required_any_check_kinds"] = ["script"]
        config["policy"]["independent_review_policy"] = {
            "enabled": False,
            "reason": "legacy synthetic engine fixture has no separate reviewer",
        }
        config["policy"]["kernel_composition_policy"] = {
            "mode": "audit",
            "reason": "legacy synthetic engine fixture has no Lean entity graph",
        }
        config["policy"]["definition_gate_policy"]["mode"] = "audit"
        for polarity in ("root", "positive", "negative"):
            config["policy"]["assertion_evidence_policy"][polarity]["required"] = False
        atomic_write_json(self.paths.config_path, config)
        self.paths = ProjectPaths.discover(self.root)

    def tearDown(self) -> None:
        self.temp.cleanup()

    def test_lean_axiom_audit_is_allowed_but_axiom_declaration_is_rejected(self) -> None:
        self._complete_candidate()
        audit = self.root / "Audit.lean"
        write(audit, "#print axioms Demo.kernelOnly\n")
        checks = load_json(self.paths.checks)
        checks["checks"][0]["inputs"].append(
            {
                "path": "Audit.lean",
                "sha256": sha256_file(audit),
                "forbidden_tokens": ["axiom"],
            }
        )
        atomic_write_json(self.paths.checks, checks)
        check_project(self.paths)

        write(audit, "axiom hiddenPremise : False\n#print axioms Demo.kernelOnly\n")
        checks = load_json(self.paths.checks)
        checks["checks"][0]["inputs"][-1]["sha256"] = sha256_file(audit)
        atomic_write_json(self.paths.checks, checks)
        with self.assertRaisesRegex(ValidationError, "contains forbidden tokens: axiom"):
            check_project(self.paths)

    def test_registered_text_inputs_reject_escape_corruption_and_require_canaries(self) -> None:
        self._complete_candidate()
        source = self.root / "math-source.md"
        source.write_bytes(b"\\[\\theta=4/7\\]\rBROKEN\tTEXT\n")
        checks = load_json(self.paths.checks)
        checks["checks"][0]["inputs"].append(
            {
                "path": "math-source.md",
                "sha256": sha256_file(source),
                "forbidden_tokens": [],
                "required_tokens": ["\\theta=4/7"],
            }
        )
        atomic_write_json(self.paths.checks, checks)
        config = load_json(self.paths.config_path)
        config["policy"]["source_text_integrity_policy"] = {
            "mode": "enforce",
            "suffixes": [".markdown", ".md", ".tex"],
            "excluded_paths": [],
            "forbid_tabs": True,
            "forbid_suspicious_tex_escapes": True,
        }
        atomic_write_json(self.paths.config_path, config)
        self.paths = ProjectPaths.discover(self.root)
        with self.assertRaisesRegex(
            ValidationError, "source-text integrity failed.*standalone carriage returns"
        ):
            check_project(self.paths)

        write(source, "\\[\\theta=4/7\\]\n")
        checks = load_json(self.paths.checks)
        checks["checks"][0]["inputs"][-1]["sha256"] = sha256_file(source)
        atomic_write_json(self.paths.checks, checks)
        check_project(self.paths)

        write(source, "\\[s=24/7\\]\n")
        checks = load_json(self.paths.checks)
        checks["checks"][0]["inputs"][-1]["sha256"] = sha256_file(source)
        atomic_write_json(self.paths.checks, checks)
        with self.assertRaisesRegex(ValidationError, "missing required tokens"):
            check_project(self.paths)

    def test_registered_text_references_reject_suspicious_deescaped_tex(self) -> None:
        source = self.root / "source.md"
        write(source, "The value is (mathcal M).\n")
        atomic_write_json(
            self.paths.references,
            {
                "schema_version": 1,
                "references": [
                    {
                        "id": "REF-CORRUPT-TEX",
                        "kind": "working-paper",
                        "path": "source.md",
                        "sha256": sha256_file(source),
                        "locator": "synthetic corrupt source",
                        "declared_taint": ["working-paper"],
                        "anchors": [],
                    }
                ],
            },
        )
        config = load_json(self.paths.config_path)
        config["policy"]["source_text_integrity_policy"] = {
            "mode": "enforce",
            "suffixes": [".markdown", ".md", ".tex"],
            "excluded_paths": [],
            "forbid_tabs": True,
            "forbid_suspicious_tex_escapes": True,
        }
        atomic_write_json(self.paths.config_path, config)
        self.paths = ProjectPaths.discover(self.root)
        with self.assertRaisesRegex(ValidationError, "suspicious de-escaped TeX token"):
            check_project(self.paths)

    def test_pdf_reference_identity_rejects_wrong_article_and_unpinned_locator(self) -> None:
        self._complete_candidate()
        source = self.root / "rosser.pdf"
        source.write_bytes(
            b"%PDF-1.4\n"
            b"1 0 obj << /Type /Catalog /Pages 2 0 R >> endobj\n"
            b"2 0 obj << /Type /Pages /Count 17 /Kids [] >> endobj\n"
            b"3 0 obj << /Title (Rosser's sieve) /Author (H. Iwaniec) >> endobj\n"
            b"%%EOF\n"
        )
        digest = sha256_file(source)
        reference = {
            "id": "REF-IWANIEC-ROSSER",
            "kind": "published-source-exact",
            "path": "rosser.pdf",
            "sha256": digest,
            "locator": "Acta Arithmetica 36 (1980), 171-202",
            "declared_taint": [],
            "anchors": [],
            "document_identity": {
                "title": "Rosser's sieve",
                "author": "H. Iwaniec",
                "publication": "Acta Arithmetica 36 (1980), 171-202",
                "page_count": 17,
                "theorem_locators": [
                    {
                        "theorem_id": "LEMMA-20",
                        "statement": "The stopped-state upper envelope (8.1).",
                        "printed_pages": [197, 198, 199, 200, 201],
                        "identity_check_ids": ["CHECK-1"],
                    }
                ],
            },
        }
        references = load_json(self.paths.references)
        references["references"].append(reference)
        atomic_write_json(self.paths.references, references)
        checks = load_json(self.paths.checks)
        checks["checks"][0]["inputs"].append(
            {"path": "rosser.pdf", "sha256": digest, "forbidden_tokens": []}
        )
        atomic_write_json(self.paths.checks, checks)
        config = load_json(self.paths.config_path)
        config["policy"]["reference_identity_policy"] = {
            "mode": "enforce",
            "required_reference_ids": ["REF-IWANIEC-ROSSER"],
        }
        atomic_write_json(self.paths.config_path, config)
        self.paths = ProjectPaths.discover(self.root)
        check_project(self.paths)

        references = load_json(self.paths.references)
        references["references"][-1]["document_identity"]["title"] = (
            "A new form of the error term in the linear sieve"
        )
        atomic_write_json(self.paths.references, references)
        with self.assertRaisesRegex(ValidationError, "PDF title mismatch"):
            check_project(self.paths)

        references["references"][-1]["document_identity"]["title"] = "Rosser's sieve"
        atomic_write_json(self.paths.references, references)
        checks = load_json(self.paths.checks)
        checks["checks"][0]["inputs"] = [
            item
            for item in checks["checks"][0]["inputs"]
            if item.get("path") != "rosser.pdf"
        ]
        atomic_write_json(self.paths.checks, checks)
        with self.assertRaisesRegex(ValidationError, "does not pin the exact PDF"):
            check_project(self.paths)

    def test_analytic_object_contract_separates_fields_capacity_and_live_layers(self) -> None:
        self._complete_candidate()
        contract_path = self.root / "analytic-object-contract.json"

        def write_contract(
            *,
            field_implication: bool,
            layer_disposition: str,
            closure_claim: bool,
            status: str,
            unit_only_assumption: bool = False,
            coefficient_consumability: str | None = None,
            coefficient_object_id: str = "SYNTHETIC-SOURCE-TARGET",
            reference_transport_status: str | None = None,
            include_transport_definition: bool = True,
            log_budget_mode: str | None = None,
            filtration_mode: str | None = None,
            second_layer_coefficient: str = "1",
            source_hypothesis_mode: str | None = None,
            variable_role_mode: str | None = None,
            joint_predicate_mode: str | None = None,
            estimate_domain_mode: str | None = None,
            coordinate_consumption_mode: str | None = None,
        ) -> None:
            evidence_check_ids = ["CHECK-1"] if status == "proved" else []
            if coefficient_consumability is None:
                coefficient_consumability = (
                    "producer" if status == "proved" else "target-only"
                )
            contract = {
                    "schema_version": 1,
                    "check_id": "CHECK-1",
                    "object_id": "SYNTHETIC-SOURCE-TARGET",
                    "exact_target": "the same source and target occurrence sum",
                    "closure_claim": closure_claim,
                    "principal_count": 1,
                    "analytic_field_count": 3,
                    "field_count_implies_modulus_capacity": field_implication,
                    "coefficient_claims": [
                        {
                            "id": "COEFF-ENDPOINT",
                            "coefficient": "7/3",
                            "relation": "upper",
                            "status": status,
                            "consumability": coefficient_consumability,
                            "object_id": coefficient_object_id,
                            "normalizer": "the same synthetic principal",
                            "principal_count": 1,
                            "required_for_endpoint": True,
                            "provenance": "synthetic exact-object coefficient gate",
                            "source_reference_ids": [],
                            "evidence_check_ids": evidence_check_ids,
                        }
                    ],
                    "source_slot_domain": [1, 2],
                    "modulus_capacity": {
                        "status": status,
                        "statement": "the complete exposed product obeys the level bound",
                        "evidence_check_ids": evidence_check_ids,
                    },
                    "obligations": [
                        {
                            "id": "OBL-SEMIPRIME-DETERMINANT",
                            "status": status,
                            "required_for_endpoint": True,
                            "kind": "joined-determinant",
                            "layer_slot_counts": [2],
                            "evidence_check_ids": evidence_check_ids,
                        }
                    ],
                    "factor_openings": [
                        {
                            "id": "OPEN-TARGET-PRIME",
                            "coordinate_id": "target-prime",
                            "identity": "Lambda(c)=sum_{uv=c} mu(u) log(v)",
                            "status": status,
                            "required_for_endpoint": True,
                            "factor_ids": ["log-quotient-v", "mobius-divisor-u"],
                            "required_obligation_ids": ["OBL-SEMIPRIME-DETERMINANT"],
                            "unit_only_assumption": unit_only_assumption,
                            "evidence_check_ids": evidence_check_ids,
                        }
                    ],
                    "source_layers": [
                        {
                            "slot_count": 1,
                            "coefficient": "0",
                            "disposition": "cancelled",
                            "required_obligation_ids": [],
                        },
                        {
                            "slot_count": 2,
                            "coefficient": second_layer_coefficient,
                            "disposition": layer_disposition,
                            "required_obligation_ids": ["OBL-SEMIPRIME-DETERMINANT"],
                        },
                    ],
                }
            if reference_transport_status is not None:
                consumption = {
                        "id": "REFCONSUME-SYNTHETIC-WEIGHT",
                        "reference_id": (
                            "REF-1"
                            if source_hypothesis_mode is not None
                            or variable_role_mode is not None
                            else "REF-SYNTHETIC"
                        ),
                        "source_signature": {
                            "carrier": "prime p",
                            "normalization": "unweighted dyadic sum",
                            "parameter_dependence": "none",
                            "weight_class": "unweighted",
                        },
                        "target_signature": {
                            "carrier": "prime p",
                            "normalization": "Poisson profile",
                            "parameter_dependence": "depends on modulus q",
                            "weight_class": "modulus-dependent smooth family",
                        },
                        "transport_status": reference_transport_status,
                        "transport_definition_ids": (
                            ["DEF-SYNTHETIC-WEIGHT-TRANSPORT"]
                            if include_transport_definition
                            else []
                        ),
                        "evidence_check_ids": (
                            ["CHECK-1"]
                            if reference_transport_status == "proved"
                            else []
                        ),
                        "exact_transport": "Fourier Type II and partial-summation Type I",
                    }
                if source_hypothesis_mode is not None or variable_role_mode is not None:
                    effective_hypothesis_mode = source_hypothesis_mode or "complete"
                    mappings = [
                        {
                            "requirement_id": "REQ-BOUNDED",
                            "source_statement": (
                                "drifted one-bounded statement"
                                if source_hypothesis_mode == "drift"
                                else "input is one-bounded"
                            ),
                            "consumer_clause": "the instantiated input is one-bounded",
                            "relation": "exact-instance",
                            "status": (
                                "open" if effective_hypothesis_mode == "open" else "proved"
                            ),
                            "transport_definition_ids": [],
                            "evidence_check_ids": (
                                [] if effective_hypothesis_mode == "open" else ["CHECK-1"]
                            ),
                            "review": "The exact instantiated source bound is retained.",
                        },
                        {
                            "requirement_id": "REQ-LENGTH",
                            "source_statement": "all length inequalities hold",
                            "consumer_clause": "all instantiated length inequalities hold",
                            "relation": "exact-instance",
                            "status": (
                                "open" if effective_hypothesis_mode == "open" else "proved"
                            ),
                            "transport_definition_ids": [],
                            "evidence_check_ids": (
                                [] if effective_hypothesis_mode == "open" else ["CHECK-1"]
                            ),
                            "review": "Every source length inequality is instantiated.",
                        },
                    ]
                    if effective_hypothesis_mode == "incomplete":
                        mappings = mappings[:1]
                    consumption["reference_contract_sha256"] = sha256_file(
                        self.root / "reference-contract.json"
                    )
                    consumption["source_requirement_mappings"] = mappings
                    consumption["extra_consumer_hypotheses"] = (
                        [
                            {
                                "id": "EXTRA-INDEPENDENT-SLOT-CAPS",
                                "statement": "three independent slot caps hold",
                                "status": "open",
                                "required_for_endpoint": True,
                                "evidence_check_ids": [],
                                "provenance": "stronger consumer interface only",
                            }
                        ]
                        if effective_hypothesis_mode == "extra-open"
                        else []
                    )
                if variable_role_mode is not None:
                    first_target_role = (
                        "linear-kloosterman-argument"
                        if variable_role_mode == "exact"
                        else "inverse-interval-parameter"
                    )
                    first_relation = {
                        "bridged": "proved-bridge",
                        "forbidden": "forbidden",
                    }.get(variable_role_mode, "exact-instance")
                    first_status = (
                        "open" if variable_role_mode == "forbidden" else "proved"
                    )
                    consumption["variable_role_mappings"] = [
                        {
                            "role_id": "ROLE-KLOOSTERMAN-FIRST",
                            "source_symbol": "m",
                            "source_role": "linear-kloosterman-argument",
                            "target_expression": "inverse(l)",
                            "target_role": first_target_role,
                            "relation": first_relation,
                            "status": first_status,
                            "required_for_endpoint": True,
                            "transport_definition_ids": (
                                ["DEF-INVERSE-TO-LINEAR-BRIDGE"]
                                if variable_role_mode == "bridged"
                                else []
                            ),
                            "evidence_check_ids": (
                                ["CHECK-1"] if first_status == "proved" else []
                            ),
                        },
                        {
                            "role_id": "ROLE-KLOOSTERMAN-MODULUS",
                            "source_symbol": "c",
                            "source_role": "modulus",
                            "target_expression": "Q",
                            "target_role": "modulus",
                            "relation": "exact-instance",
                            "status": "proved",
                            "required_for_endpoint": True,
                            "transport_definition_ids": [],
                            "evidence_check_ids": ["CHECK-1"],
                        },
                    ]
                contract["reference_consumptions"] = [consumption]
            if log_budget_mode is not None:
                budget_status = "open" if log_budget_mode == "open" else "proved"
                claimed_exponent = "-1" if log_budget_mode == "arithmetic-mismatch" else "-2"
                contract["asymptotic_log_budget"] = {
                    "object_id": "SYNTHETIC-SOURCE-TARGET",
                    "variable": "X",
                    "normalizer": "the same synthetic principal",
                    "base_mass": {
                        "object_id": "SYNTHETIC-SOURCE-TARGET",
                        "carrier": "complete unsieved occurrence family",
                        "log_exponent": "1",
                        "status": budget_status,
                        "evidence_check_ids": ["CHECK-1"] if budget_status == "proved" else [],
                        "source_reference_ids": [],
                        "provenance": "exact complete-family mass ledger",
                    },
                    "steps": [
                        {
                            "id": "LOG-A-SIEVE",
                            "object_id": "SYNTHETIC-SOURCE-TARGET",
                            "operation": "sieve-saving",
                            "carrier_before": "complete unsieved occurrence family",
                            "carrier_after": "four-coordinate sifted family",
                            "log_exponent_delta": "-4",
                            "status": budget_status,
                            "evidence_check_ids": ["CHECK-1"] if budget_status == "proved" else [],
                            "source_reference_ids": [],
                            "provenance": "dimension-four simple sieve",
                        },
                        {
                            "id": "LOG-B-TARGET-WEIGHT",
                            "object_id": "SYNTHETIC-SOURCE-TARGET",
                            "operation": "target-weight",
                            "carrier_before": "four-coordinate sifted family",
                            "carrier_after": "weighted endpoint family",
                            "log_exponent_delta": "1",
                            "status": budget_status,
                            "evidence_check_ids": ["CHECK-1"] if budget_status == "proved" else [],
                            "source_reference_ids": [],
                            "provenance": "literal target logarithmic weight",
                        },
                    ],
                    "endpoint": {
                        "object_id": "SYNTHETIC-SOURCE-TARGET",
                        "carrier": "weighted endpoint family",
                        "claimed_log_exponent": claimed_exponent,
                        "benchmark_log_exponent": "-1",
                        "relation": "little-o",
                        "status": budget_status,
                        "evidence_check_ids": ["CHECK-1"] if budget_status == "proved" else [],
                        "provenance": "exact exponent comparison",
                    },
                }
            if filtration_mode is not None:
                source_signature = {
                    "coefficient_attachment": "lambda(d)(-1)^card(S) before summation",
                    "filter_predicate": "F0 < d*prod(S)",
                    "filter_scope": "inside the (d,S) occurrence sum",
                    "summation_indices": "d and selected subset S",
                }
                target_signature = dict(source_signature)
                if filtration_mode != "exact":
                    target_signature = {
                        "coefficient_attachment": "U times P2 after separate summation",
                        "filter_predicate": "high after forming the total coefficient",
                        "filter_scope": "outside the occurrence sum",
                        "summation_indices": "selected cardinality only",
                    }
                contract["filtration_transports"] = [
                    {
                        "id": "FILTER-HIGH-COMBINED-MODULUS",
                        "source_signature": source_signature,
                        "target_signature": target_signature,
                        "transport_status": (
                            "open" if filtration_mode == "moved-open" else "proved"
                        ),
                        "transport_definition_ids": (
                            ["DEF-SYNTHETIC-FILTER-TRANSPORT"]
                            if filtration_mode == "moved-open"
                            else []
                        ),
                        "evidence_check_ids": (
                            ["CHECK-1"] if filtration_mode in {"exact", "moved"} else []
                        ),
                        "exact_transport": "retain the high filter on every exact occurrence",
                    }
                ]
            if joint_predicate_mode is not None:
                joint_status = (
                    "open"
                    if joint_predicate_mode in {"dropped", "open"}
                    else "proved"
                )
                encoding_mode = (
                    "dropped"
                    if joint_predicate_mode == "dropped"
                    else "disjoint-support"
                )
                contract["joint_predicate_transports"] = [
                    {
                        "id": "JOINT-SQUAREFREE-THREE-SLOTS",
                        "coordinate_ids": ["q1", "q2", "q3"],
                        "source_joint_predicate": (
                            "q1*q2*q3 is squarefree, equivalently the three prime "
                            "inventories are pairwise disjoint"
                        ),
                        "target_encoding": (
                            "the scalar coordinate supports are pairwise disjoint"
                            if encoding_mode == "disjoint-support"
                            else "no target-side encoding"
                        ),
                        "encoding_scope": "every scalar convolution term",
                        "encoding_mode": encoding_mode,
                        "transport_status": joint_status,
                        "transport_definition_ids": (
                            []
                            if joint_predicate_mode in {"dropped", "open", "proved-no-definition"}
                            else ["DEF-SYNTHETIC-DISJOINT-SUPPORT"]
                        ),
                        "evidence_check_ids": (
                            ["CHECK-1"] if joint_status == "proved" else []
                        ),
                        "exact_transport": "partition the prime supports before convolution",
                    }
                ]
            if estimate_domain_mode is not None:
                estimate_status = (
                    "open" if estimate_domain_mode == "open" else "proved"
                )
                contract["estimate_domain_transports"] = [
                    {
                        "id": "ESTIMATE-DENSITY-TO-CENTERED",
                        "source_domain": "density-main-term",
                        "target_domain": "centered-correlation",
                        "source_object": "Euler density sum over repeated boxes",
                        "target_object": "actual-minus-principal correlation row",
                        "transport_status": estimate_status,
                        "transport_definition_ids": (
                            []
                            if estimate_domain_mode in {"open", "proved-no-definition"}
                            else ["DEF-SYNTHETIC-CENTERED-TRANSFER"]
                        ),
                        "evidence_check_ids": (
                            ["CHECK-1"] if estimate_status == "proved" else []
                        ),
                        "exact_transport": (
                            "separate the factorable actual remainder before "
                            "applying the density estimate"
                        ),
                    }
                ]
            if coordinate_consumption_mode is not None:
                coordinate_status = (
                    "open"
                    if coordinate_consumption_mode in {"dropped", "open"}
                    else "proved"
                )
                coordinate_mode = (
                    "dropped"
                    if coordinate_consumption_mode == "dropped"
                    else "coefficient"
                )
                contract["coordinate_consumptions"] = [
                    {
                        "id": "COORDINATE-SELECTED-PRIME",
                        "coordinate_id": "selected-prime-p",
                        "source_role": "Ramaré-selected physical prime occurrence",
                        "target_role": "Siegel-Walfisz N-coordinate coefficient",
                        "consumption_scope": "every selected-prime analytic atom",
                        "consumption_mode": coordinate_mode,
                        "consumption_status": coordinate_status,
                        "transport_definition_ids": (
                            []
                            if coordinate_consumption_mode
                            in {"dropped", "open", "proved-no-definition"}
                            else ["DEF-SYNTHETIC-SELECTED-PRIME-CONSUMPTION"]
                        ),
                        "evidence_check_ids": (
                            ["CHECK-1"] if coordinate_status == "proved" else []
                        ),
                        "exact_transport": (
                            "the selected occurrence becomes the first product sequence"
                        ),
                    }
                ]
            atomic_write_json(contract_path, contract)
            checks = load_json(self.paths.checks)
            check = checks["checks"][0]
            digest = sha256_file(contract_path)
            pin = {
                "path": "analytic-object-contract.json",
                "sha256": digest,
                "forbidden_tokens": [],
            }
            check["analytic_object_contract"] = {
                "path": pin["path"],
                "sha256": pin["sha256"],
            }
            check["inputs"] = [
                item
                for item in check["inputs"]
                if item.get("path") != "analytic-object-contract.json"
            ]
            check["inputs"].append(pin)
            atomic_write_json(self.paths.checks, checks)

        config = load_json(self.paths.config_path)
        config["policy"]["analytic_object_contract_policy"] = {
            "mode": "enforce",
            "required_check_ids": ["CHECK-1"],
            "required_edge_ids": ["EDGE-TARGET"],
            "promoted_edge_statuses": ["candidate", "earned"],
            "required_principal_count": 1,
            "require_coefficient_claims": True,
        }
        atomic_write_json(self.paths.config_path, config)
        self.paths = ProjectPaths.discover(self.root)

        write_contract(
            field_implication=True,
            layer_disposition="retained-open",
            closure_claim=False,
            status="open",
        )
        with self.assertRaisesRegex(
            ValidationError, "field_count_implies_modulus_capacity=false"
        ):
            check_project(self.paths)

        write_contract(
            field_implication=False,
            layer_disposition="cancelled",
            closure_claim=False,
            status="open",
        )
        with self.assertRaisesRegex(ValidationError, "silently cancels nonzero source layer 2"):
            check_project(self.paths)

        write_contract(
            field_implication=False,
            layer_disposition="retained-open",
            closure_claim=False,
            status="open",
            unit_only_assumption=True,
        )
        with self.assertRaisesRegex(ValidationError, "unit_only_assumption=false"):
            check_project(self.paths)

        write_contract(
            field_implication=False,
            layer_disposition="retained-open",
            closure_claim=False,
            status="open",
        )
        with self.assertRaisesRegex(
            ValidationError, "cannot be promoted while analytic object contracts remain open"
        ):
            check_project(self.paths)

        write_contract(
            field_implication=False,
            layer_disposition="retained-open",
            closure_claim=False,
            status="open",
            coefficient_consumability="producer",
        )
        with self.assertRaisesRegex(
            ValidationError, "promotes an open coefficient target to a producer"
        ):
            check_project(self.paths)

        write_contract(
            field_implication=False,
            layer_disposition="retained-open",
            closure_claim=False,
            status="open",
            coefficient_object_id="WRONG-OBJECT",
        )
        with self.assertRaisesRegex(ValidationError, "changes the contracted object"):
            check_project(self.paths)

        write_contract(
            field_implication=False,
            layer_disposition="retained-proved",
            closure_claim=True,
            status="proved",
        )
        check_project(self.paths)

        write_contract(
            field_implication=False,
            layer_disposition="retained-proved",
            closure_claim=True,
            status="proved",
            second_layer_coefficient="-1",
        )
        check_project(self.paths)

        config = load_json(self.paths.config_path)
        config["policy"]["analytic_object_contract_policy"][
            "required_log_budget_check_ids"
        ] = ["CHECK-1"]
        atomic_write_json(self.paths.config_path, config)
        self.paths = ProjectPaths.discover(self.root)
        with self.assertRaisesRegex(
            ValidationError, "no asymptotic log budget"
        ):
            check_project(self.paths)

        write_contract(
            field_implication=False,
            layer_disposition="retained-proved",
            closure_claim=True,
            status="proved",
            reference_transport_status="proved",
            log_budget_mode="arithmetic-mismatch",
        )
        with self.assertRaisesRegex(ValidationError, "log budget arithmetic mismatch"):
            check_project(self.paths)

        write_contract(
            field_implication=False,
            layer_disposition="retained-proved",
            closure_claim=True,
            status="proved",
            reference_transport_status="proved",
            log_budget_mode="open",
        )
        with self.assertRaisesRegex(ValidationError, "open analytic log budget rows"):
            check_project(self.paths)

        write_contract(
            field_implication=False,
            layer_disposition="retained-proved",
            closure_claim=True,
            status="proved",
            reference_transport_status="proved",
            log_budget_mode="proved",
        )
        check_project(self.paths)

        config = load_json(self.paths.config_path)
        config["policy"]["analytic_object_contract_policy"].pop(
            "required_log_budget_check_ids"
        )
        config["policy"]["analytic_object_contract_policy"][
            "required_filtration_check_ids"
        ] = ["CHECK-1"]
        atomic_write_json(self.paths.config_path, config)
        self.paths = ProjectPaths.discover(self.root)
        write_contract(
            field_implication=False,
            layer_disposition="retained-proved",
            closure_claim=True,
            status="proved",
            reference_transport_status="proved",
            filtration_mode="moved",
        )
        with self.assertRaisesRegex(
            ValidationError, "moves or changes an occurrence filter"
        ):
            check_project(self.paths)

        write_contract(
            field_implication=False,
            layer_disposition="retained-proved",
            closure_claim=True,
            status="proved",
            reference_transport_status="proved",
            filtration_mode="exact",
        )
        check_project(self.paths)

        config = load_json(self.paths.config_path)
        config["policy"]["analytic_object_contract_policy"].pop(
            "required_filtration_check_ids"
        )
        config["policy"]["analytic_object_contract_policy"][
            "required_reference_consumption_check_ids"
        ] = ["CHECK-1"]
        atomic_write_json(self.paths.config_path, config)
        self.paths = ProjectPaths.discover(self.root)
        write_contract(
            field_implication=False,
            layer_disposition="retained-proved",
            closure_claim=True,
            status="proved",
        )
        with self.assertRaisesRegex(
            ValidationError, "no source-consumer signature ledger"
        ):
            check_project(self.paths)

        write_contract(
            field_implication=False,
            layer_disposition="retained-proved",
            closure_claim=True,
            status="proved",
            reference_transport_status="open",
        )
        with self.assertRaisesRegex(
            ValidationError, "closure with open source-consumer transports"
        ):
            check_project(self.paths)

        write_contract(
            field_implication=False,
            layer_disposition="retained-proved",
            closure_claim=True,
            status="proved",
            reference_transport_status="proved",
            include_transport_definition=False,
        )
        with self.assertRaisesRegex(
            ValidationError, "without a transport definition"
        ):
            check_project(self.paths)

        write_contract(
            field_implication=False,
            layer_disposition="retained-proved",
            closure_claim=True,
            status="proved",
            reference_transport_status="proved",
        )
        check_project(self.paths)

        config = load_json(self.paths.config_path)
        config["policy"]["analytic_object_contract_policy"][
            "required_reference_hypothesis_mapping_check_ids"
        ] = ["CHECK-1"]
        atomic_write_json(self.paths.config_path, config)
        self.paths = ProjectPaths.discover(self.root)
        with self.assertRaisesRegex(
            ValidationError, "has no source-hypothesis ledger"
        ):
            check_project(self.paths)

        write_contract(
            field_implication=False,
            layer_disposition="retained-proved",
            closure_claim=True,
            status="proved",
            reference_transport_status="proved",
            source_hypothesis_mode="incomplete",
        )
        with self.assertRaisesRegex(
            ValidationError, "does not exactly cover source requirements"
        ):
            check_project(self.paths)

        write_contract(
            field_implication=False,
            layer_disposition="retained-proved",
            closure_claim=True,
            status="proved",
            reference_transport_status="proved",
            source_hypothesis_mode="drift",
        )
        with self.assertRaisesRegex(
            ValidationError, "source statement drifted"
        ):
            check_project(self.paths)

        write_contract(
            field_implication=False,
            layer_disposition="retained-proved",
            closure_claim=True,
            status="proved",
            reference_transport_status="proved",
            source_hypothesis_mode="open",
        )
        with self.assertRaisesRegex(
            ValidationError, "closure with open source-hypothesis mappings"
        ):
            check_project(self.paths)

        write_contract(
            field_implication=False,
            layer_disposition="retained-proved",
            closure_claim=True,
            status="proved",
            reference_transport_status="proved",
            source_hypothesis_mode="extra-open",
        )
        with self.assertRaisesRegex(
            ValidationError, "closure with open extra consumer hypotheses"
        ):
            check_project(self.paths)

        write_contract(
            field_implication=False,
            layer_disposition="retained-proved",
            closure_claim=True,
            status="proved",
            reference_transport_status="proved",
            source_hypothesis_mode="complete",
        )
        check_project(self.paths)

        config = load_json(self.paths.config_path)
        config["policy"]["analytic_object_contract_policy"][
            "required_reference_variable_role_mapping_check_ids"
        ] = ["CHECK-1"]
        atomic_write_json(self.paths.config_path, config)
        self.paths = ProjectPaths.discover(self.root)
        with self.assertRaisesRegex(
            ValidationError, "has no theorem-variable role ledger"
        ):
            check_project(self.paths)

        write_contract(
            field_implication=False,
            layer_disposition="retained-proved",
            closure_claim=True,
            status="proved",
            reference_transport_status="proved",
            source_hypothesis_mode="complete",
            variable_role_mode="mismatched-exact",
        )
        with self.assertRaisesRegex(
            ValidationError, "changes linear-kloosterman-argument to "
            "inverse-interval-parameter but claims exact-instance"
        ):
            check_project(self.paths)

        write_contract(
            field_implication=False,
            layer_disposition="retained-proved",
            closure_claim=True,
            status="proved",
            reference_transport_status="proved",
            source_hypothesis_mode="complete",
            variable_role_mode="forbidden",
        )
        with self.assertRaisesRegex(
            ValidationError, "closure with open or forbidden theorem-variable role"
        ):
            check_project(self.paths)

        write_contract(
            field_implication=False,
            layer_disposition="retained-proved",
            closure_claim=True,
            status="proved",
            reference_transport_status="proved",
            source_hypothesis_mode="complete",
            variable_role_mode="bridged",
        )
        check_project(self.paths)

        config = load_json(self.paths.config_path)
        config["policy"]["analytic_object_contract_policy"].pop(
            "required_reference_variable_role_mapping_check_ids"
        )
        atomic_write_json(self.paths.config_path, config)
        self.paths = ProjectPaths.discover(self.root)

        config = load_json(self.paths.config_path)
        config["policy"]["analytic_object_contract_policy"][
            "required_joint_predicate_check_ids"
        ] = ["CHECK-1"]
        atomic_write_json(self.paths.config_path, config)
        self.paths = ProjectPaths.discover(self.root)
        with self.assertRaisesRegex(
            ValidationError, "no cross-coordinate joint-predicate ledger"
        ):
            check_project(self.paths)

        write_contract(
            field_implication=False,
            layer_disposition="retained-proved",
            closure_claim=True,
            status="proved",
            reference_transport_status="proved",
            source_hypothesis_mode="complete",
            joint_predicate_mode="dropped",
        )
        with self.assertRaisesRegex(
            ValidationError, "closure with open or dropped joint predicates"
        ):
            check_project(self.paths)

        write_contract(
            field_implication=False,
            layer_disposition="retained-proved",
            closure_claim=True,
            status="proved",
            reference_transport_status="proved",
            source_hypothesis_mode="complete",
            joint_predicate_mode="proved-no-definition",
        )
        with self.assertRaisesRegex(
            ValidationError, "proved encoding without a transport definition"
        ):
            check_project(self.paths)

        write_contract(
            field_implication=False,
            layer_disposition="retained-proved",
            closure_claim=True,
            status="proved",
            reference_transport_status="proved",
            source_hypothesis_mode="complete",
            joint_predicate_mode="proved",
        )
        check_project(self.paths)

        config = load_json(self.paths.config_path)
        config["policy"]["analytic_object_contract_policy"].pop(
            "required_joint_predicate_check_ids"
        )
        config["policy"]["analytic_object_contract_policy"][
            "required_estimate_domain_check_ids"
        ] = ["CHECK-1"]
        atomic_write_json(self.paths.config_path, config)
        self.paths = ProjectPaths.discover(self.root)
        with self.assertRaisesRegex(
            ValidationError, "no estimate-domain ledger"
        ):
            write_contract(
                field_implication=False,
                layer_disposition="retained-proved",
                closure_claim=True,
                status="proved",
                reference_transport_status="proved",
                source_hypothesis_mode="complete",
            )
            check_project(self.paths)

        write_contract(
            field_implication=False,
            layer_disposition="retained-proved",
            closure_claim=True,
            status="proved",
            reference_transport_status="proved",
            source_hypothesis_mode="complete",
            estimate_domain_mode="open",
        )
        with self.assertRaisesRegex(
            ValidationError, "closure with open estimate-domain transports"
        ):
            check_project(self.paths)

        write_contract(
            field_implication=False,
            layer_disposition="retained-proved",
            closure_claim=True,
            status="proved",
            reference_transport_status="proved",
            source_hypothesis_mode="complete",
            estimate_domain_mode="proved-no-definition",
        )
        with self.assertRaisesRegex(
            ValidationError, "changes estimate domain or object without a transport definition"
        ):
            check_project(self.paths)

        write_contract(
            field_implication=False,
            layer_disposition="retained-proved",
            closure_claim=True,
            status="proved",
            reference_transport_status="proved",
            source_hypothesis_mode="complete",
            estimate_domain_mode="proved",
        )
        check_project(self.paths)

        config = load_json(self.paths.config_path)
        config["policy"]["analytic_object_contract_policy"].pop(
            "required_estimate_domain_check_ids"
        )
        config["policy"]["analytic_object_contract_policy"][
            "required_coordinate_consumption_check_ids"
        ] = ["CHECK-1"]
        atomic_write_json(self.paths.config_path, config)
        self.paths = ProjectPaths.discover(self.root)
        write_contract(
            field_implication=False,
            layer_disposition="retained-proved",
            closure_claim=True,
            status="proved",
            reference_transport_status="proved",
            source_hypothesis_mode="complete",
        )
        with self.assertRaisesRegex(
            ValidationError, "no coordinate-consumption ledger"
        ):
            check_project(self.paths)

        write_contract(
            field_implication=False,
            layer_disposition="retained-proved",
            closure_claim=True,
            status="proved",
            reference_transport_status="proved",
            source_hypothesis_mode="complete",
            coordinate_consumption_mode="dropped",
        )
        with self.assertRaisesRegex(
            ValidationError, "closure with open or dropped coordinate consumptions"
        ):
            check_project(self.paths)

        write_contract(
            field_implication=False,
            layer_disposition="retained-proved",
            closure_claim=True,
            status="proved",
            reference_transport_status="proved",
            source_hypothesis_mode="complete",
            coordinate_consumption_mode="proved-no-definition",
        )
        with self.assertRaisesRegex(
            ValidationError, "proved consumption without a transport definition"
        ):
            check_project(self.paths)

        write_contract(
            field_implication=False,
            layer_disposition="retained-proved",
            closure_claim=True,
            status="proved",
            reference_transport_status="proved",
            source_hypothesis_mode="complete",
            coordinate_consumption_mode="proved",
        )
        check_project(self.paths)

    def test_initial_project_is_open_and_valid(self) -> None:
        report = check_project(self.paths)
        status = graph_status(report.graph)
        self.assertFalse(status.target_closed)
        self.assertEqual([edge["id"] for edge in status.frontier], ["EDGE-TARGET"])

    def test_route_lineage_cycle_is_rejected(self) -> None:
        write(self.root / "route.md", "route lineage evidence\n")
        digest = sha256_file(self.root / "route.md")
        routes = []
        for route_id, predecessor_id, transform in (
            ("ROUTE-A", "ROUTE-B", "transform-a"),
            ("ROUTE-B", "ROUTE-A", "transform-b"),
        ):
            routes.append(
                {
                    "id": route_id,
                    "edge_id": "EDGE-TARGET",
                    "status": "unclaimed",
                    "lineage_kind": "child",
                    "predecessor_route_ids": [predecessor_id],
                    "fingerprint": {
                        "object": "synthetic-target",
                        "transform": transform,
                        "interface": "target-interface",
                        "failure": "not-yet-tested",
                    },
                    "reason": "",
                    "evidence_path": "route.md",
                    "evidence_sha256": digest,
                }
            )
        atomic_write_json(
            self.paths.routes,
            {"schema_version": 1, "routes": routes},
        )
        with self.assertRaisesRegex(ValidationError, "route lineage contains a directed cycle"):
            check_project(self.paths)

    def test_dead_child_does_not_hide_live_parent_tip(self) -> None:
        graph = load_json(self.paths.graph)
        routes = {
            "schema_version": 1,
            "routes": [
                {
                    "id": "ROUTE-PARENT",
                    "edge_id": "EDGE-TARGET",
                    "status": "active",
                    "lineage_kind": "root",
                    "predecessor_route_ids": [],
                },
                {
                    "id": "ROUTE-DEAD-CHILD",
                    "edge_id": "EDGE-TARGET",
                    "status": "retired",
                    "lineage_kind": "child",
                    "predecessor_route_ids": ["ROUTE-PARENT"],
                },
            ],
        }
        status = build_status(graph, routes=routes)
        self.assertEqual(status["route_lineage_leaf_ids"], ["ROUTE-DEAD-CHILD"])
        self.assertEqual(status["live_route_lineage_leaf_ids"], ["ROUTE-PARENT"])

    def test_required_attribution_distinguishes_source_claim_from_project_patch(self) -> None:
        config = load_json(self.paths.config_path)
        config["policy"]["require_attribution"] = True
        atomic_write_json(self.paths.config_path, config)
        self.paths = ProjectPaths.discover(self.root)
        with self.assertRaisesRegex(ValidationError, "claim CLAIM-ROOT has no attribution"):
            check_project(self.paths)

        write(self.root / "source.txt", "SOURCE CLAIM\n")
        atomic_write_json(
            self.paths.references,
            {
                "schema_version": 1,
                "references": [
                    {
                        "id": "REF-SOURCE",
                        "kind": "working-paper",
                        "path": "source.txt",
                        "sha256": sha256_file(self.root / "source.txt"),
                        "locator": "source claim",
                        "declared_taint": ["working-paper"],
                        "anchors": [
                            {"text": "SOURCE CLAIM", "min_count": 1, "max_count": 1}
                        ],
                    }
                ],
            },
        )
        project_attribution = {
            "statement_origin": "project",
            "proof_origin": "none",
            "external_creators": [],
            "project_creators": ["project-authors"],
            "source_reference_ids": [],
            "project_contributions": ["problem-formulation"],
            "note": "Project-local statement.",
        }
        mixed_attribution = {
            "statement_origin": "external-source",
            "proof_origin": "mixed",
            "external_creators": ["Source Author"],
            "project_creators": ["project-authors"],
            "source_reference_ids": ["REF-SOURCE"],
            "project_contributions": ["audit", "patch"],
            "note": "The source states the claim; the project audits and patches it.",
        }
        graph = load_json(self.paths.graph)
        graph["claims"][0]["attribution"] = project_attribution
        graph["claims"][1]["attribution"] = mixed_attribution
        graph["edges"][0]["attribution"] = mixed_attribution
        atomic_write_json(self.paths.graph, graph)
        check_project(self.paths)

        graph["edges"][0]["attribution"]["source_reference_ids"] = ["REF-UNKNOWN"]
        atomic_write_json(self.paths.graph, graph)
        with self.assertRaisesRegex(ValidationError, "unknown source references"):
            check_project(self.paths)

    def test_strict_assertion_evidence_covers_roots_and_negative_routes(self) -> None:
        config = load_json(self.paths.config_path)
        config["policy"]["assertion_evidence_policy"] = {
            "root": {"required": True, "allowed_modes": ["machine"]},
            "positive": {"required": True, "allowed_modes": ["machine"]},
            "negative": {"required": True, "allowed_modes": ["machine"]},
        }
        atomic_write_json(self.paths.config_path, config)
        self.paths = ProjectPaths.discover(self.root)
        with self.assertRaisesRegex(
            ValidationError, "root claim CLAIM-ROOT has no strict assertion_evidence"
        ):
            check_project(self.paths)

        write(self.root / "root-statement.txt", "Declared background root.\n")
        write(self.root / "negative-statement.txt", "This exact route is retired.\n")
        write(
            self.root / "assertion_check.py",
            "print('STRICT-ASSERTION-EVIDENCE-PASS')\n",
        )
        root_statement_sha = sha256_file(self.root / "root-statement.txt")
        negative_statement_sha = sha256_file(self.root / "negative-statement.txt")
        check_script_sha = sha256_file(self.root / "assertion_check.py")
        graph = load_json(self.paths.graph)
        root_claim = graph["claims"][0]
        root_subject_sha = sha256_json(root_claim)
        write(self.root / "route.md", "Exact retired-route evidence.\n")
        route = {
            "id": "ROUTE-NEGATIVE",
            "edge_id": "EDGE-TARGET",
            "status": "retired",
            "lineage_kind": "root",
            "predecessor_route_ids": [],
            "fingerprint": {
                "object": "synthetic-target",
                "transform": "failed-transform",
                "interface": "exact-interface",
                "failure": "machine-disproved",
            },
            "reason": "The exact registered implementation is machine-disproved.",
            "evidence_path": "route.md",
            "evidence_sha256": sha256_file(self.root / "route.md"),
        }
        root_statement = {
            "path": "root-statement.txt",
            "sha256": root_statement_sha,
        }
        negative_statement = {
            "path": "negative-statement.txt",
            "sha256": negative_statement_sha,
        }
        atomic_write_json(
            self.root / "root-machine-binding.json",
            {
                "schema_version": 1,
                "subject_sha256": root_subject_sha,
                "statement": root_statement,
                "check_ids": ["CHECK-ROOT-ASSERTION"],
                "reference_ids": [],
                "type_contract": {
                    "object": "synthetic declared background",
                    "scope": "root input",
                    "normalization": "project-canonical",
                    "quantifiers": "none",
                    "conclusion": "Declared background root.",
                },
            },
        )
        atomic_write_json(
            self.root / "negative-machine-binding.json",
            {
                "schema_version": 1,
                "subject_sha256": sha256_json(route),
                "statement": negative_statement,
                "check_ids": ["CHECK-NEGATIVE-ASSERTION"],
                "reference_ids": [],
                "type_contract": {
                    "object": "exact synthetic route",
                    "scope": "this route only",
                    "normalization": "project-canonical",
                    "quantifiers": "none",
                    "conclusion": "This exact route is retired.",
                },
            },
        )
        root_binding_sha = sha256_file(self.root / "root-machine-binding.json")
        negative_binding_sha = sha256_file(self.root / "negative-machine-binding.json")
        checks = {
            "schema_version": 1,
            "checks": [
                {
                    "id": "CHECK-ROOT-ASSERTION",
                    "kind": "script",
                    "command": [sys.executable, "assertion_check.py"],
                    "cwd": ".",
                    "timeout_seconds": 30,
                    "required_exit_code": 0,
                    "required_stdout_regex": "STRICT-ASSERTION-EVIDENCE-PASS",
                    "assumptions": [],
                    "inputs": [
                        {
                            "path": "assertion_check.py",
                            "sha256": check_script_sha,
                            "forbidden_tokens": [],
                        },
                        {
                            "path": "root-statement.txt",
                            "sha256": root_statement_sha,
                            "forbidden_tokens": [],
                        },
                        {
                            "path": "root-machine-binding.json",
                            "sha256": root_binding_sha,
                            "forbidden_tokens": [],
                        },
                    ],
                },
                {
                    "id": "CHECK-NEGATIVE-ASSERTION",
                    "kind": "script",
                    "command": [sys.executable, "assertion_check.py"],
                    "cwd": ".",
                    "timeout_seconds": 30,
                    "required_exit_code": 0,
                    "required_stdout_regex": "STRICT-ASSERTION-EVIDENCE-PASS",
                    "assumptions": [],
                    "inputs": [
                        {
                            "path": "assertion_check.py",
                            "sha256": check_script_sha,
                            "forbidden_tokens": [],
                        },
                        {
                            "path": "negative-statement.txt",
                            "sha256": negative_statement_sha,
                            "forbidden_tokens": [],
                        },
                        {
                            "path": "negative-machine-binding.json",
                            "sha256": negative_binding_sha,
                            "forbidden_tokens": [],
                        },
                    ],
                },
            ],
        }
        atomic_write_json(self.paths.checks, checks)

        root_claim["assertion_evidence"] = {
            "mode": "machine",
            "subject_sha256": root_subject_sha,
            "statement": root_statement,
            "machine_binding_manifest": {
                "path": "root-machine-binding.json",
                "sha256": root_binding_sha,
            },
            "reference_ids": [],
            "check_ids": ["CHECK-ROOT-ASSERTION"],
        }
        atomic_write_json(self.paths.graph, graph)
        with patch("proof_engine.gates._run_check") as runner:
            report = check_project(self.paths)
        runner.assert_not_called()
        self.assertEqual(report.checks_run, [])
        check_project(self.paths, run_checks=True)

        graph = load_json(self.paths.graph)
        graph["edges"][0]["status"] = "candidate"
        atomic_write_json(self.paths.graph, graph)
        with self.assertRaisesRegex(
            ValidationError, "positive edge EDGE-TARGET has no strict assertion_evidence"
        ):
            check_project(self.paths)
        graph["edges"][0]["status"] = "unclaimed"
        atomic_write_json(self.paths.graph, graph)

        config = load_json(self.paths.config_path)
        config["policy"]["require_branch_exhaustion"] = False
        atomic_write_json(self.paths.config_path, config)
        self.paths = ProjectPaths.discover(self.root)
        graph = load_json(self.paths.graph)
        graph["edges"][0]["status"] = "retired"
        graph["edges"][0]["retired_reason"] = "Exact route family exhausted."
        atomic_write_json(self.paths.graph, graph)
        with self.assertRaisesRegex(
            ValidationError, "forbids bare retired edges"
        ):
            check_project(self.paths)
        graph["edges"][0]["status"] = "unclaimed"
        graph["edges"][0].pop("retired_reason")
        atomic_write_json(self.paths.graph, graph)

        atomic_write_json(
            self.paths.routes,
            {"schema_version": 1, "routes": [route]},
        )
        with self.assertRaisesRegex(
            ValidationError, "retired route ROUTE-NEGATIVE has no strict assertion_evidence"
        ):
            check_project(self.paths)

        route["assertion_evidence"] = {
            "mode": "machine",
            "subject_sha256": sha256_json(route),
            "statement": negative_statement,
            "machine_binding_manifest": {
                "path": "negative-machine-binding.json",
                "sha256": negative_binding_sha,
            },
            "reference_ids": [],
            "check_ids": ["CHECK-NEGATIVE-ASSERTION"],
        }
        atomic_write_json(
            self.paths.routes,
            {"schema_version": 1, "routes": [route]},
        )
        report = check_project(self.paths, run_checks=True)
        self.assertEqual(
            [item.check_id for item in report.checks_run],
            ["CHECK-NEGATIVE-ASSERTION", "CHECK-ROOT-ASSERTION"],
        )

    def test_assertion_policy_separates_roots_positive_derivations_and_negatives(self) -> None:
        config = load_json(self.paths.config_path)
        config["policy"]["assertion_evidence_policy"] = {
            "root": {
                "required": False,
                "allowed_modes": ["machine", "reference-gate"],
            },
            "positive": {"required": False, "allowed_modes": ["machine"]},
            "negative": {
                "required": True,
                "allowed_modes": ["reviewed-artifact"],
            },
        }
        atomic_write_json(self.paths.config_path, config)
        self.paths = ProjectPaths.discover(self.root)
        write(self.root / "route.md", "Exact reviewed retirement evidence.\n")
        write(self.root / "negative.txt", "Only this exact route is retired.\n")
        route = {
            "id": "ROUTE-REVIEWED",
            "edge_id": "EDGE-TARGET",
            "status": "retired",
            "lineage_kind": "root",
            "predecessor_route_ids": [],
            "fingerprint": {
                "object": "synthetic-target",
                "transform": "reviewed-transform",
                "interface": "exact-interface",
                "failure": "documented-obstruction",
            },
            "reason": "The exact registered implementation has a reviewed obstruction.",
            "evidence_path": "route.md",
            "evidence_sha256": sha256_file(self.root / "route.md"),
        }
        route["assertion_evidence"] = {
            "mode": "reviewed-artifact",
            "subject_sha256": sha256_json(route),
            "statement": {
                "path": "negative.txt",
                "sha256": sha256_file(self.root / "negative.txt"),
            },
            "reference_ids": [],
            "check_ids": [],
            "artifacts": [
                {
                    "path": "route.md",
                    "sha256": sha256_file(self.root / "route.md"),
                }
            ],
            "review": {
                "reviewer": "test-reviewer",
                "reviewed_at": "2026-08-15T00:00:00Z",
                "scope": "this exact route only; no claim exhaustion",
                "verdict": "supports-exact-assertion",
            },
        }
        atomic_write_json(
            self.paths.routes,
            {"schema_version": 1, "routes": [route]},
        )
        check_project(self.paths)

        config = load_json(self.paths.config_path)
        config["policy"]["assertion_evidence_policy"]["negative"][
            "allowed_modes"
        ] = ["machine"]
        atomic_write_json(self.paths.config_path, config)
        self.paths = ProjectPaths.discover(self.root)
        with self.assertRaisesRegex(
            ValidationError, "reviewed-artifact.*not allowed"
        ):
            check_project(self.paths)

    def test_reference_gate_can_supply_a_root_but_not_a_derived_positive_edge(self) -> None:
        self._complete_candidate()
        graph = load_json(self.paths.graph)
        root_claim = graph["claims"][0]
        root_subject_sha = sha256_json(root_claim)
        write(
            self.root / "root-reference-statement.txt",
            "synthetic conclusion\ninput is one-bounded\nall length inequalities hold\n",
        )
        statement = {
            "path": "root-reference-statement.txt",
            "sha256": sha256_file(self.root / "root-reference-statement.txt"),
        }
        references = load_json(self.paths.references)
        contract_sha = references["references"][0]["contract"]["sha256"]
        manifest = {
            "schema_version": 1,
            "subject_sha256": root_subject_sha,
            "references": [
                {
                    "reference_id": "REF-1",
                    "contract_sha256": contract_sha,
                    "consumer_clause": "synthetic conclusion",
                    "requirement_mappings": [
                        {
                            "requirement_id": "REQ-BOUNDED",
                            "mode": "exact",
                            "consumer_clause": "input is one-bounded",
                        },
                        {
                            "requirement_id": "REQ-LENGTH",
                            "mode": "exact",
                            "consumer_clause": "all length inequalities hold",
                        },
                    ],
                }
            ],
        }
        atomic_write_json(self.root / "root-reference-manifest.json", manifest)
        root_claim["assertion_evidence"] = {
            "mode": "reference-gate",
            "subject_sha256": root_subject_sha,
            "statement": statement,
            "reference_ids": ["REF-1"],
            "check_ids": [],
            "reference_contract_manifest": {
                "path": "root-reference-manifest.json",
                "sha256": sha256_file(self.root / "root-reference-manifest.json"),
            },
        }
        atomic_write_json(self.paths.graph, graph)
        config = load_json(self.paths.config_path)
        config["policy"]["assertion_evidence_policy"] = {
            "root": {
                "required": True,
                "allowed_modes": ["machine", "reference-gate"],
            },
            "positive": {"required": False, "allowed_modes": ["machine"]},
            "negative": {
                "required": False,
                "allowed_modes": ["machine", "reviewed-artifact"],
            },
        }
        atomic_write_json(self.paths.config_path, config)
        self.paths = ProjectPaths.discover(self.root)
        check_project(self.paths)

        graph = load_json(self.paths.graph)
        edge = graph["edges"][0]
        positive_subject = _positive_edge_assertion_subject(edge)
        edge["assertion_evidence"] = {
            "mode": "reference-gate",
            "subject_sha256": sha256_json(positive_subject),
            "statement": statement,
            "reference_ids": ["REF-1"],
            "check_ids": [],
            "reference_contract_manifest": {
                "path": "root-reference-manifest.json",
                "sha256": sha256_file(self.root / "root-reference-manifest.json"),
            },
        }
        atomic_write_json(self.paths.graph, graph)
        config = load_json(self.paths.config_path)
        config["policy"]["assertion_evidence_policy"]["positive"]["required"] = True
        atomic_write_json(self.paths.config_path, config)
        self.paths = ProjectPaths.discover(self.root)
        with self.assertRaisesRegex(
            ValidationError, "reference-gate.*not allowed"
        ):
            check_project(self.paths)

        graph = load_json(self.paths.graph)
        edge = graph["edges"][0]
        edge.pop("assertion_evidence")
        positive_subject_sha = sha256_json(_positive_edge_assertion_subject(edge))
        write(
            self.root / "derived-machine-statement.txt",
            "exact target statement\nsynthetic conclusion\n"
            "input is one-bounded\nall length inequalities hold\n",
        )
        derived_statement = {
            "path": "derived-machine-statement.txt",
            "sha256": sha256_file(self.root / "derived-machine-statement.txt"),
        }
        derived_reference_manifest = {
            "schema_version": 1,
            "subject_sha256": positive_subject_sha,
            "references": manifest["references"],
        }
        atomic_write_json(
            self.root / "derived-reference-manifest.json",
            derived_reference_manifest,
        )
        atomic_write_json(
            self.root / "derived-machine-binding.json",
            {
                "schema_version": 1,
                "subject_sha256": positive_subject_sha,
                "statement": derived_statement,
                "check_ids": ["CHECK-1"],
                "reference_ids": ["REF-1"],
                "type_contract": {
                    "object": "synthetic exact target",
                    "scope": "derived positive edge",
                    "normalization": "project-canonical",
                    "quantifiers": "all synthetic inputs satisfying the exact source requirements",
                    "conclusion": "exact target statement",
                },
            },
        )
        derived_reference_sha = sha256_file(
            self.root / "derived-reference-manifest.json"
        )
        derived_binding_sha = sha256_file(self.root / "derived-machine-binding.json")
        checks = load_json(self.paths.checks)
        checks["checks"][0]["kind"] = "script"
        checks["checks"][0]["inputs"].extend(
            [
                {
                    "path": "derived-machine-statement.txt",
                    "sha256": derived_statement["sha256"],
                    "forbidden_tokens": [],
                },
                {
                    "path": "derived-machine-binding.json",
                    "sha256": derived_binding_sha,
                    "forbidden_tokens": [],
                },
                {
                    "path": "derived-reference-manifest.json",
                    "sha256": derived_reference_sha,
                    "forbidden_tokens": [],
                },
            ]
        )
        atomic_write_json(self.paths.checks, checks)
        config = load_json(self.paths.config_path)
        config["policy"]["positive_required_check_kinds"] = []
        config["policy"]["positive_required_any_check_kinds"] = []
        atomic_write_json(self.paths.config_path, config)
        self.paths = ProjectPaths.discover(self.root)
        edge["assertion_evidence"] = {
            "mode": "machine",
            "subject_sha256": positive_subject_sha,
            "statement": derived_statement,
            "reference_ids": ["REF-1"],
            "check_ids": ["CHECK-1"],
            "machine_binding_manifest": {
                "path": "derived-machine-binding.json",
                "sha256": derived_binding_sha,
            },
            "reference_contract_manifest": {
                "path": "derived-reference-manifest.json",
                "sha256": derived_reference_sha,
            },
        }
        atomic_write_json(self.paths.graph, graph)
        check_project(self.paths, run_checks=True)

    def _complete_candidate(self) -> None:
        write(self.root / "reference.txt", "REFERENCE-ANCHOR\n")
        write(self.root / "proof.txt", "checked proof object\n")
        write(self.root / "statement.txt", "exact target statement\n")
        write(self.root / "source.tex", "canonical target source\n")
        write(self.root / "strength.md", "exact parent-to-target implication\n")
        write(self.root / "scope.md", "same problem, same object, same normalization\n")
        write(self.root / "resource.md", "budget cell used exactly once\n")
        write(self.root / "route.md", "route fingerprint evidence\n")
        write(self.root / "check.py", "print('FORMAL-CHECK-PASS')\n")
        atomic_write_json(
            self.root / "reference-contract.json",
            {
                "schema_version": 1,
                "reference_id": "REF-1",
                "theorem_id": "Synthetic theorem",
                "source_locator": "synthetic reference",
                "conclusion": "synthetic conclusion",
                "requirements": [
                    {"id": "REQ-BOUNDED", "statement": "input is one-bounded"},
                    {"id": "REQ-LENGTH", "statement": "all length inequalities hold"},
                ],
                "variable_roles": [
                    {
                        "id": "ROLE-KLOOSTERMAN-FIRST",
                        "symbol": "m",
                        "role": "linear-kloosterman-argument",
                        "statement": "m is the first linear Kloosterman argument",
                    },
                    {
                        "id": "ROLE-KLOOSTERMAN-MODULUS",
                        "symbol": "c",
                        "role": "modulus",
                        "statement": "c is the fixed Kloosterman modulus",
                    },
                ],
            },
        )
        contract_sha = sha256_file(self.root / "reference-contract.json")
        atomic_write_json(
            self.root / "reference-contract-manifest.json",
            {
                "schema_version": 1,
                "binding_id": "BIND-1",
                "references": [
                    {
                        "reference_id": "REF-1",
                        "contract_sha256": contract_sha,
                        "requirement_mappings": [
                            {
                                "requirement_id": "REQ-BOUNDED",
                                "mode": "exact",
                                "consumer_clause": "input is one-bounded",
                                "review": "The consumer retains the exact source bound.",
                            },
                            {
                                "requirement_id": "REQ-LENGTH",
                                "mode": "exact",
                                "consumer_clause": "all length inequalities hold",
                                "review": "Every source length inequality is checked.",
                            },
                        ],
                    }
                ],
            },
        )

        graph = load_json(self.paths.graph)
        edge = edge_index(graph)["EDGE-TARGET"]
        edge["status"] = "candidate"
        edge["owner"] = None
        edge["evidence"] = {
            "references": ["REF-1"],
            "checks": ["CHECK-1"],
            "bindings": ["BIND-1"],
            "strengths": ["STRENGTH-1"],
            "scopes": ["SCOPE-1"],
            "resources": ["USE-1"],
            "routes": ["ROUTE-1"],
        }
        atomic_write_json(self.paths.graph, graph)

        atomic_write_json(
            self.paths.references,
            {
                "schema_version": 1,
                "references": [
                    {
                        "id": "REF-1",
                        "kind": "literature",
                        "path": "reference.txt",
                        "sha256": sha256_file(self.root / "reference.txt"),
                        "locator": "synthetic reference",
                        "declared_taint": [],
                        "contract": {
                            "path": "reference-contract.json",
                            "sha256": contract_sha,
                        },
                        "anchors": [
                            {"text": "REFERENCE-ANCHOR", "min_count": 1, "max_count": 1}
                        ],
                    }
                ],
            },
        )
        atomic_write_json(
            self.paths.checks,
            {
                "schema_version": 1,
                "checks": [
                    {
                        "id": "CHECK-1",
                        "kind": "script",
                        "command": [sys.executable, "check.py"],
                        "cwd": ".",
                        "timeout_seconds": 30,
                        "required_exit_code": 0,
                        "required_stdout_regex": "FORMAL-CHECK-PASS",
                        "assumptions": [],
                        "inputs": [
                            {
                                "path": "check.py",
                                "sha256": sha256_file(self.root / "check.py"),
                                "forbidden_tokens": ["sorry", "admit"],
                            },
                            {
                                "path": "proof.txt",
                                "sha256": sha256_file(self.root / "proof.txt"),
                                "forbidden_tokens": [],
                            },
                            {
                                "path": "statement.txt",
                                "sha256": sha256_file(self.root / "statement.txt"),
                                "forbidden_tokens": [],
                            },
                            {
                                "path": "source.tex",
                                "sha256": sha256_file(self.root / "source.tex"),
                                "forbidden_tokens": [],
                            },
                            {
                                "path": "reference.txt",
                                "sha256": sha256_file(self.root / "reference.txt"),
                                "forbidden_tokens": [],
                            },
                            {
                                "path": "reference-contract.json",
                                "sha256": contract_sha,
                                "forbidden_tokens": [],
                            },
                            {
                                "path": "reference-contract-manifest.json",
                                "sha256": sha256_file(
                                    self.root / "reference-contract-manifest.json"
                                ),
                                "forbidden_tokens": [],
                            },
                        ],
                    }
                ],
            },
        )
        atomic_write_json(
            self.paths.bindings,
            {
                "schema_version": 1,
                "bindings": [
                    {
                        "id": "BIND-1",
                        "edge_id": "EDGE-TARGET",
                        "claim_id": "CLAIM-TARGET",
                        "object": {
                            "path": "proof.txt",
                            "sha256": sha256_file(self.root / "proof.txt"),
                        },
                        "statement": {
                            "path": "statement.txt",
                            "sha256": sha256_file(self.root / "statement.txt"),
                        },
                        "source": {
                            "path": "source.tex",
                            "sha256": sha256_file(self.root / "source.tex"),
                        },
                        "reference_ids": ["REF-1"],
                        "check_ids": ["CHECK-1"],
                        "reference_contract_manifest": {
                            "path": "reference-contract-manifest.json",
                            "sha256": sha256_file(
                                self.root / "reference-contract-manifest.json"
                            ),
                        },
                        "notes": "synthetic exact binding",
                    }
                ],
            },
        )
        atomic_write_json(
            self.paths.strengths,
            {
                "schema_version": 1,
                "strengths": [
                    {
                        "id": "STRENGTH-1",
                        "edge_id": "EDGE-TARGET",
                        "input_claim_ids": ["CLAIM-ROOT"],
                        "output_claim_id": "CLAIM-TARGET",
                        "input_claim_sha256s": {
                            "CLAIM-ROOT": sha256_json(
                                next(
                                    item
                                    for item in graph["claims"]
                                    if item["id"] == "CLAIM-ROOT"
                                )
                            )
                        },
                        "output_claim_sha256": sha256_json(
                            next(
                                item
                                for item in graph["claims"]
                                if item["id"] == "CLAIM-TARGET"
                            )
                        ),
                        "mode": "exact",
                        "evidence_path": "strength.md",
                        "evidence_sha256": sha256_file(self.root / "strength.md"),
                    }
                ],
            },
        )
        acceptance_hash = sha256_bytes(edge["acceptance"].encode("utf-8"))
        atomic_write_json(
            self.paths.scopes,
            {
                "schema_version": 1,
                "scopes": [
                    {
                        "id": "SCOPE-1",
                        "edge_id": "EDGE-TARGET",
                        "classification": "direct-target",
                        "acceptance_sha256": acceptance_hash,
                        "output_claim_sha256": sha256_json(
                            next(
                                item
                                for item in graph["claims"]
                                if item["id"] == "CLAIM-TARGET"
                            )
                        ),
                        "allow_direct_target": True,
                        "harder_than_parent": False,
                        "evidence_path": "scope.md",
                        "evidence_sha256": sha256_file(self.root / "scope.md"),
                        "reviewer": "unit-test",
                    }
                ],
            },
        )
        atomic_write_json(
            self.paths.resources,
            {
                "schema_version": 1,
                "resources": [{"id": "BUDGET-1", "kind": "proof-budget", "capacity": "1"}],
                "consumptions": [
                    {
                        "id": "USE-1",
                        "edge_id": "EDGE-TARGET",
                        "resource_id": "BUDGET-1",
                        "amount": "1",
                        "unique_key": "target-budget-cell",
                        "evidence_path": "resource.md",
                        "evidence_sha256": sha256_file(self.root / "resource.md"),
                    }
                ],
            },
        )
        atomic_write_json(
            self.paths.routes,
            {
                "schema_version": 1,
                "routes": [
                    {
                        "id": "ROUTE-1",
                        "edge_id": "EDGE-TARGET",
                        "status": "candidate",
                        "lineage_kind": "root",
                        "predecessor_route_ids": [],
                        "fingerprint": {
                            "object": "synthetic-target",
                            "transform": "exact-reduction",
                            "interface": "formal-check",
                            "failure": "none",
                        },
                        "reason": "",
                        "evidence_path": "route.md",
                        "evidence_sha256": sha256_file(self.root / "route.md"),
                    }
                ],
            },
        )

    def test_atomic_candidate_to_earned_transition(self) -> None:
        self._complete_candidate()
        pending = prepare(self.paths, "EDGE-TARGET")
        receipt = apply(self.paths, pending)
        graph = load_json(self.paths.graph)
        self.assertEqual(edge_index(graph)["EDGE-TARGET"]["status"], "earned")
        self.assertIn("CLAIM-TARGET", reachable_claims(graph))
        self.assertTrue(receipt.is_file())
        receipt_data = load_json(receipt)
        self.assertTrue(receipt_data["target_closed_after"])
        self.assertEqual(len(receipt_data["machine_check_receipts"]), 1)
        check_project(self.paths)
        self.assertEqual(load_json(self.paths.routes)["routes"][0]["status"], "earned")

    def test_reference_free_project_proof_can_transition(self) -> None:
        self._complete_candidate()
        graph = load_json(self.paths.graph)
        edge = edge_index(graph)["EDGE-TARGET"]
        edge["requirements"] = {"references": False}
        edge["evidence"]["references"] = []
        edge["taint"] = []
        atomic_write_json(self.paths.graph, graph)

        bindings = load_json(self.paths.bindings)
        binding = bindings["bindings"][0]
        binding["reference_ids"] = []
        binding.pop("reference_contract_manifest")
        atomic_write_json(self.paths.bindings, bindings)

        pending = prepare(self.paths, "EDGE-TARGET")
        apply(self.paths, pending)
        graph = load_json(self.paths.graph)
        self.assertIn("CLAIM-TARGET", reachable_claims(graph))
        self.assertEqual(edge_index(graph)["EDGE-TARGET"]["status"], "earned")

    def test_stale_transition_does_not_change_reachability(self) -> None:
        self._complete_candidate()
        pending = prepare(self.paths, "EDGE-TARGET")
        graph = load_json(self.paths.graph)
        graph["edges"][0]["title"] = "drifted after preparation"
        atomic_write_json(self.paths.graph, graph)
        with self.assertRaises(ValidationError):
            apply(self.paths, pending)
        self.assertNotIn("CLAIM-TARGET", reachable_claims(load_json(self.paths.graph)))

    def test_reference_drift_fails_closed(self) -> None:
        self._complete_candidate()
        write(self.root / "reference.txt", "DRIFTED\n")
        with self.assertRaises(ValidationError):
            check_project(self.paths, prospective_edge="EDGE-TARGET")

    def test_reference_taint_cannot_be_laundered(self) -> None:
        self._complete_candidate()
        references = load_json(self.paths.references)
        references["references"][0]["declared_taint"] = ["REFERENCE-AXIOM"]
        atomic_write_json(self.paths.references, references)
        with self.assertRaises(ValidationError):
            check_project(self.paths, prospective_edge="EDGE-TARGET")

    def test_binding_must_be_consumed_by_its_checker(self) -> None:
        self._complete_candidate()
        checks = load_json(self.paths.checks)
        checks["checks"][0]["inputs"] = checks["checks"][0]["inputs"][:1]
        atomic_write_json(self.paths.checks, checks)
        with self.assertRaises(ValidationError):
            check_project(self.paths, prospective_edge="EDGE-TARGET")

    def test_canonical_binding_source_drift_fails_closed(self) -> None:
        self._complete_candidate()
        write(self.root / "source.tex", "changed canonical target source\n")
        with self.assertRaises(ValidationError):
            check_project(self.paths, prospective_edge="EDGE-TARGET")

    def test_reference_contract_requires_every_source_clause(self) -> None:
        self._complete_candidate()
        manifest_path = self.root / "reference-contract-manifest.json"
        manifest = load_json(manifest_path)
        manifest["references"][0]["requirement_mappings"] = manifest["references"][0][
            "requirement_mappings"
        ][:1]
        atomic_write_json(manifest_path, manifest)
        bindings = load_json(self.paths.bindings)
        bindings["bindings"][0]["reference_contract_manifest"]["sha256"] = sha256_file(
            manifest_path
        )
        atomic_write_json(self.paths.bindings, bindings)
        checks = load_json(self.paths.checks)
        manifest_input = next(
            item
            for item in checks["checks"][0]["inputs"]
            if item["path"] == "reference-contract-manifest.json"
        )
        manifest_input["sha256"] = sha256_file(manifest_path)
        atomic_write_json(self.paths.checks, checks)
        with self.assertRaisesRegex(ValidationError, "exact source requirements"):
            check_project(self.paths, prospective_edge="EDGE-TARGET")

    def test_reference_contract_bridge_must_already_be_reachable(self) -> None:
        self._complete_candidate()
        manifest_path = self.root / "reference-contract-manifest.json"
        manifest = load_json(manifest_path)
        mapping = manifest["references"][0]["requirement_mappings"][0]
        mapping["mode"] = "bridge"
        mapping["consumer_clause"] = "input is divisor-bounded"
        mapping["bridge_claim_id"] = "CLAIM-TARGET"
        atomic_write_json(manifest_path, manifest)
        bindings = load_json(self.paths.bindings)
        bindings["bindings"][0]["reference_contract_manifest"]["sha256"] = sha256_file(
            manifest_path
        )
        atomic_write_json(self.paths.bindings, bindings)
        checks = load_json(self.paths.checks)
        manifest_input = next(
            item
            for item in checks["checks"][0]["inputs"]
            if item["path"] == "reference-contract-manifest.json"
        )
        manifest_input["sha256"] = sha256_file(manifest_path)
        atomic_write_json(self.paths.checks, checks)
        with self.assertRaisesRegex(ValidationError, "bridge is not already reachable"):
            check_project(self.paths, prospective_edge="EDGE-TARGET")

    def test_positive_reference_kind_is_fail_closed(self) -> None:
        self._complete_candidate()
        config = load_json(self.paths.config_path)
        config["policy"]["positive_reference_kinds"] = ["source-exact-admitted"]
        atomic_write_json(self.paths.config_path, config)
        with self.assertRaises(ValidationError):
            check_project(
                ProjectPaths.discover(self.root),
                prospective_edge="EDGE-TARGET",
            )

    def test_positive_required_check_kind_is_fail_closed(self) -> None:
        self._complete_candidate()
        checks = load_json(self.paths.checks)
        checks["checks"][0]["kind"] = "certificate"
        atomic_write_json(self.paths.checks, checks)
        with self.assertRaisesRegex(
            ValidationError, "needs at least one positive check kind"
        ):
            check_project(self.paths, prospective_edge="EDGE-TARGET")

    def test_all_declared_checks_must_be_bound(self) -> None:
        self._complete_candidate()
        bindings = load_json(self.paths.bindings)
        bindings["bindings"][0]["check_ids"] = []
        atomic_write_json(self.paths.bindings, bindings)
        with self.assertRaises(ValidationError):
            check_project(self.paths, prospective_edge="EDGE-TARGET")

    def test_claim_semantic_drift_invalidates_strength_and_scope(self) -> None:
        self._complete_candidate()
        graph = load_json(self.paths.graph)
        target = next(item for item in graph["claims"] if item["id"] == "CLAIM-TARGET")
        target["semantic_profile"]["normalization"] = "changed-normalization"
        atomic_write_json(self.paths.graph, graph)
        with self.assertRaises(ValidationError):
            check_project(self.paths, prospective_edge="EDGE-TARGET")

    def test_exact_resource_overrun_fails_closed(self) -> None:
        self._complete_candidate()
        resources = load_json(self.paths.resources)
        resources["resources"][0]["capacity"] = "1/2"
        atomic_write_json(self.paths.resources, resources)
        with self.assertRaises(ValidationError):
            check_project(self.paths, prospective_edge="EDGE-TARGET")

    def test_runtime_update_makes_prepared_transition_stale(self) -> None:
        self._complete_candidate()
        pending = prepare(self.paths, "EDGE-TARGET")
        install = load_json(self.paths.install_record)
        install["version"] = "1.0.1"
        atomic_write_json(self.paths.install_record, install)
        with self.assertRaises(ValidationError):
            apply(self.paths, pending)
        self.assertNotIn("CLAIM-TARGET", reachable_claims(load_json(self.paths.graph)))

    def test_runtime_update_refuses_local_managed_edits(self) -> None:
        launcher = self.root / "proof-engine.ps1"
        write(launcher, "locally modified\n")
        with self.assertRaises(ConflictError):
            install_project(self.root, update_only=True)

    def test_runtime_adoption_replaces_only_managed_files_and_records_hashes(self) -> None:
        launcher = self.root / "proof-engine.ps1"
        config_before = load_json(self.paths.config_path)
        graph_before = load_json(self.paths.graph)
        write(launcher, "locally modified\n")
        previous = sha256_file(launcher)

        record = install_project(
            self.root,
            update_only=True,
            adopt_managed_runtime=True,
        )

        self.assertEqual(load_json(self.paths.config_path), config_before)
        self.assertEqual(load_json(self.paths.graph), graph_before)
        self.assertEqual(sha256_file(launcher), record["managed_files"]["proof-engine.ps1"])
        receipts = sorted((self.root / ".proof-engine" / "migration").glob(
            "runtime-adoption-*.json"
        ))
        self.assertEqual(len(receipts), 1)
        receipt = load_json(receipts[0])
        adopted = {item["path"]: item for item in receipt["adopted_files"]}
        self.assertEqual(adopted["proof-engine.ps1"]["previous_sha256"], previous)
        self.assertTrue(receipt["project_data_preserved"])

    def test_runtime_update_repins_only_managed_runtime_check_inputs(self) -> None:
        project_input = self.root / "project-owned.txt"
        write(project_input, "project-owned\n")
        stale_runtime_pin = "0" * 64
        project_pin = sha256_file(project_input)
        atomic_write_json(
            self.paths.checks,
            {
                "schema_version": 1,
                "checks": [
                    {
                        "id": "CHECK-MANAGED-RUNTIME",
                        "inputs": [
                            {
                                "path": ".proof-engine/runtime/proof_engine/cli.py",
                                "sha256": stale_runtime_pin,
                                "forbidden_tokens": [],
                            },
                            {
                                "path": "project-owned.txt",
                                "sha256": project_pin,
                                "forbidden_tokens": [],
                            },
                        ],
                    }
                ],
            },
        )

        record = install_project(self.root, update_only=True)
        checks = load_json(self.paths.checks)
        inputs = {item["path"]: item for item in checks["checks"][0]["inputs"]}
        self.assertEqual(
            inputs[".proof-engine/runtime/proof_engine/cli.py"]["sha256"],
            record["managed_files"][".proof-engine/runtime/proof_engine/cli.py"],
        )
        self.assertEqual(inputs["project-owned.txt"]["sha256"], project_pin)
        self.assertEqual(len(record["migrated_managed_check_inputs"]), 1)
        self.assertEqual(
            record["migrated_managed_check_inputs"][0]["previous_pinned_sha256"],
            stale_runtime_pin,
        )

    def test_runtime_adoption_repins_managed_check_input_after_local_drift(self) -> None:
        runtime_relative = ".proof-engine/runtime/proof_engine/cli.py"
        runtime_path = self.root / runtime_relative
        stale_runtime_pin = "0" * 64
        atomic_write_json(
            self.paths.checks,
            {
                "schema_version": 1,
                "checks": [
                    {
                        "id": "CHECK-ADOPTED-MANAGED-RUNTIME",
                        "inputs": [
                            {
                                "path": runtime_relative,
                                "sha256": stale_runtime_pin,
                                "forbidden_tokens": [],
                            }
                        ],
                    }
                ],
            },
        )
        runtime_path.write_text(
            runtime_path.read_text(encoding="utf-8") + "\n# local runtime drift\n",
            encoding="utf-8",
        )

        record = install_project(
            self.root,
            update_only=True,
            adopt_managed_runtime=True,
        )
        checks = load_json(self.paths.checks)
        pin = checks["checks"][0]["inputs"][0]
        self.assertEqual(pin["sha256"], record["managed_files"][runtime_relative])
        self.assertEqual(len(record["migrated_managed_check_inputs"]), 1)
        self.assertEqual(
            record["migrated_managed_check_inputs"][0]["previous_pinned_sha256"],
            stale_runtime_pin,
        )

    @unittest.skipUnless(sys.platform == "win32", "PowerShell launcher is Windows-only")
    def test_powershell_launcher_preserves_native_stderr_and_exit_code(self) -> None:
        launcher_target = self.root / ".proof-engine" / "proof-engine.py"
        write(
            launcher_target,
            "import sys\nsys.stderr.write('harmless native warning\\n')\n"
            "raise SystemExit(7)\n",
        )
        stdout_path = self.root / "launcher.stdout"
        stderr_path = self.root / "launcher.stderr"
        with stdout_path.open("w", encoding="utf-8") as stdout, stderr_path.open(
            "w", encoding="utf-8"
        ) as stderr:
            completed = subprocess.run(
                [
                    "powershell.exe",
                    "-NoProfile",
                    "-File",
                    str(self.root / "proof-engine.ps1"),
                ],
                cwd=self.root,
                stdin=subprocess.DEVNULL,
                stdout=stdout,
                stderr=stderr,
                text=True,
                check=False,
            )
        self.assertEqual(completed.returncode, 7)
        self.assertIn(
            "harmless native warning", stderr_path.read_text(encoding="utf-8")
        )


if __name__ == "__main__":
    unittest.main()
