from __future__ import annotations

import io
import re
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

from proof_engine.cli import _cmd_lean_attest, main as cli_main
from proof_engine.definitions import (
    definition_gate_policy,
    validate_definition_registry,
)
from proof_engine.errors import ValidationError
from proof_engine.gates import (
    CheckReceipt,
    _kernel_composition_policy,
    _positive_edge_assertion_subject,
    _semantic_interface_policy,
    _validate_earned_transition_receipts,
    assertion_subject_sha256,
)
from proof_engine.io import canonical_bytes, load_json, sha256_file, sha256_json
from proof_engine.installer import install_project
from proof_engine.lean_graph import (
    _declarations,
    _lean_review_assurance,
    _resolve_dependencies,
    _validate_kernelization_actor_review,
    build_graph_kernel_composition_contract,
    prepare_lean_entity_build,
)
from proof_engine.paths import ProjectPaths
from proof_engine.status import build_status
from proof_engine.trust_policy import (
    edge_review_contract_sha256,
    independent_review_policy,
    machine_assurance,
)


class TrustDefaultsTest(unittest.TestCase):
    def test_omitted_trust_policies_are_strict(self) -> None:
        self.assertTrue(independent_review_policy({})["enabled"])
        self.assertEqual(_semantic_interface_policy({})["mode"], "enforce")
        self.assertEqual(_kernel_composition_policy({})["mode"], "enforce")
        empty_kernel = _kernel_composition_policy(
            {"kernel_composition_policy": {}}
        )
        self.assertEqual(empty_kernel["mode"], "enforce")
        self.assertTrue(empty_kernel["explicit"])
        definition = definition_gate_policy({})
        self.assertEqual(definition["mode"], "enforce")
        self.assertEqual(
            definition["required_edge_statuses"], ["candidate", "earned"]
        )
        self.assertEqual(
            definition["required_route_statuses"], ["candidate", "earned"]
        )

    def test_review_opt_out_requires_reason(self) -> None:
        with self.assertRaisesRegex(ValidationError, "requires"):
            independent_review_policy(
                {"independent_review_policy": {"enabled": False}}
            )
        policy = independent_review_policy(
            {
                "independent_review_policy": {
                    "enabled": False,
                    "reason": "legacy project is not migrated",
                }
            }
        )
        self.assertEqual(policy["reason"], "legacy project is not migrated")

    def test_reduced_pending_assurance_never_claims_machine_check(self) -> None:
        assurance = machine_assurance(
            {"enabled": False, "reason": "legacy", "explicit": True},
            machine_verification="pending",
            policy_reduced_reasons=["kernel-composition:audit"],
        )
        self.assertEqual(assurance["label"], "policy-reduced-pending-machine")
        self.assertEqual(assurance["machine_verification"], "pending")

    def test_closed_status_is_conservative_without_validated_assurance(self) -> None:
        graph = {
            "graph_id": "G",
            "target_claim_id": "T",
            "root_claim_ids": ["R"],
            "claims": [{"id": "R"}, {"id": "T"}],
            "edges": [
                {
                    "id": "E",
                    "inputs": ["R"],
                    "output": "T",
                    "status": "earned",
                }
            ],
        }
        payload = build_status(graph)
        self.assertTrue(payload["target_closed"])
        self.assertEqual(payload["assurance_label"], "closed-graph-unverified")
        supplied = build_status(
            graph,
            assurance={
                "machine_verification": "verified",
                "independent_review": "declared-recorded",
                "label": "machine-checked-edge-graph",
                "policy_reduced_reasons": ["kernel-composition:audit"],
            },
        )
        self.assertEqual(supplied["assurance_label"], "machine-checked-edge-graph")

    def test_lean_review_assurance_binds_distinct_verification_owner(self) -> None:
        paths = SimpleNamespace(
            config={"policy": {"independent_review_policy": {"enabled": True}}}
        )
        attestation = {
            "reviewer": "reviewer-stable",
            "contract_sha256": "0" * 64,
        }
        with patch(
            "proof_engine.lean_graph.validate_atomicity_attestation",
            return_value=attestation,
        ):
            with self.assertRaisesRegex(
                ValidationError, "durable implementation or verification owner"
            ):
                _lean_review_assurance(paths, {})
            with self.assertRaisesRegex(
                ValidationError, "same identity"
            ):
                _lean_review_assurance(
                    paths,
                    {},
                    implementer_id="reviewer-stable",
                )
            assurance = _lean_review_assurance(
                paths,
                {},
                implementer_id="implementer-stable",
            )
        self.assertEqual(
            assurance["label"],
            "machine-verified-declared-independent-review-recorded",
        )

    def test_default_lean_attestation_requires_declared_reviewer_actor(self) -> None:
        paths = SimpleNamespace(
            config={"policy": {"independent_review_policy": {"enabled": True}}}
        )
        args = SimpleNamespace(entity="ENT", agent_id=None)
        with (
            patch("proof_engine.cli._project", return_value=paths),
            patch("proof_engine.cli._load_config", return_value=SimpleNamespace()),
        ):
            with self.assertRaisesRegex(
                ValidationError, "requires --agent-id"
            ):
                _cmd_lean_attest(args)

    def test_default_edge_exhaustion_refuses_unbound_negative_claim(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            root = Path(raw)
            install_project(root, project_id="negative-default")
            evidence = root / "route.md"
            evidence.write_text("exact retired route evidence\n", encoding="utf-8")
            common = ["--project", str(root)]
            self.assertEqual(
                cli_main(
                    common
                    + [
                        "route",
                        "register",
                        "ROUTE-1",
                        "--edge",
                        "EDGE-TARGET",
                        "--object",
                        "object",
                        "--transform",
                        "transform",
                        "--interface",
                        "interface",
                        "--failure",
                        "failed",
                        "--evidence",
                        "route.md",
                    ]
                ),
                0,
            )
            self.assertEqual(
                cli_main(
                    common
                    + [
                        "route",
                        "retire",
                        "ROUTE-1",
                        "--reason",
                        "local route failure",
                        "--evidence",
                        "route.md",
                    ]
                ),
                0,
            )
            self.assertEqual(
                cli_main(
                    common
                    + [
                        "edge",
                        "retire",
                        "EDGE-TARGET",
                        "--reason",
                        "all registered routes covered",
                        "--basis",
                        "finite-complete-enumeration",
                        "--evidence",
                        "route.md",
                    ]
                ),
                2,
            )
            graph = load_json(root / ".proof-engine" / "data" / "graph.json")
            self.assertEqual(graph["edges"][0]["status"], "unclaimed")

    def test_default_edge_exhaustion_accepts_exact_stable_machine_subject(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as raw:
            root = Path(raw)
            install_project(root, project_id="negative-machine-default")
            (root / "route.md").write_text(
                "exact retired route and exhaustion evidence\n",
                encoding="utf-8",
            )
            (root / "exhaustion.txt").write_text(
                "Every registered route for EDGE-TARGET is exhausted.\n",
                encoding="utf-8",
            )
            common = ["--project", str(root)]
            self.assertEqual(
                cli_main(
                    common
                    + [
                        "route",
                        "register",
                        "ROUTE-1",
                        "--edge",
                        "EDGE-TARGET",
                        "--object",
                        "object",
                        "--transform",
                        "transform",
                        "--interface",
                        "interface",
                        "--failure",
                        "failed",
                        "--evidence",
                        "route.md",
                    ]
                ),
                0,
            )
            self.assertEqual(
                cli_main(
                    common
                    + [
                        "route",
                        "retire",
                        "ROUTE-1",
                        "--reason",
                        "local route failure",
                        "--evidence",
                        "route.md",
                    ]
                ),
                0,
            )
            certified_at = "2026-10-23T00:00:00+00:00"
            subject = {
                "schema_version": 1,
                "scope": "edge-routes",
                "covered_route_ids": ["ROUTE-1"],
                "basis": "finite-complete-enumeration",
                "reason": "all registered routes covered",
                "evidence_path": "route.md",
                "evidence_sha256": sha256_file(root / "route.md"),
                "certified_at": certified_at,
            }
            statement = {
                "path": "exhaustion.txt",
                "sha256": sha256_file(root / "exhaustion.txt"),
            }
            binding = {
                "schema_version": 1,
                "subject_sha256": sha256_json(subject),
                "statement": statement,
                "check_ids": ["CHECK-EXHAUSTION"],
                "reference_ids": [],
                "type_contract": {
                    "object": "EDGE-TARGET route family",
                    "scope": "the exact registered route inventory",
                    "normalization": "registered route identity",
                    "quantifiers": "every registered route",
                    "conclusion": (
                        "Every registered route for EDGE-TARGET is exhausted."
                    ),
                },
            }
            binding_path = root / "exhaustion-binding.json"
            binding_path.write_bytes(canonical_bytes(binding))
            assertion = {
                "mode": "machine",
                "subject_sha256": sha256_json(subject),
                "statement": statement,
                "machine_binding_manifest": {
                    "path": "exhaustion-binding.json",
                    "sha256": sha256_file(binding_path),
                },
                "reference_ids": [],
                "check_ids": ["CHECK-EXHAUSTION"],
            }
            assertion_path = root / "exhaustion-assertion.json"
            assertion_path.write_bytes(canonical_bytes(assertion))
            checks_path = root / ".proof-engine" / "data" / "checks.json"
            checks_path.write_bytes(
                canonical_bytes(
                    {
                        "schema_version": 1,
                        "checks": [
                            {
                                "id": "CHECK-EXHAUSTION",
                                "kind": "script",
                                "command": [
                                    sys.executable,
                                    "-c",
                                    "print('EXHAUSTION-OK')",
                                ],
                                "cwd": ".",
                                "timeout_seconds": 30,
                                "required_exit_code": 0,
                                "required_stdout_regex": "EXHAUSTION-OK",
                                "assumptions": [],
                                "inputs": [
                                    {**statement, "forbidden_tokens": []},
                                    {
                                        "path": "exhaustion-binding.json",
                                        "sha256": sha256_file(binding_path),
                                        "forbidden_tokens": [],
                                    },
                                ],
                            }
                        ],
                    }
                )
            )
            self.assertEqual(
                cli_main(
                    common
                    + [
                        "edge",
                        "retire",
                        "EDGE-TARGET",
                        "--reason",
                        subject["reason"],
                        "--basis",
                        subject["basis"],
                        "--evidence",
                        "route.md",
                        "--certified-at",
                        certified_at,
                        "--assertion-manifest",
                        "exhaustion-assertion.json",
                    ]
                ),
                0,
            )
            self.assertEqual(cli_main(common + ["check", "--run"]), 0)
            graph_path = root / ".proof-engine" / "data" / "graph.json"
            graph = load_json(graph_path)
            self.assertEqual(graph["edges"][0]["status"], "retired")
            graph["edges"][0]["exhaustion"]["certified_at"] = (
                "2026-10-23T00:00:01+00:00"
            )
            graph_path.write_bytes(canonical_bytes(graph))
            self.assertEqual(cli_main(common + ["check"]), 2)

    def test_kernelization_actor_review_blocks_same_signer_before_build(self) -> None:
        paths = SimpleNamespace(
            config={"policy": {"independent_review_policy": {"enabled": True}}}
        )
        config = SimpleNamespace()
        attestation = {
            "reviewer": "reviewer-stable",
            "contract_sha256": "0" * 64,
        }
        with (
            patch(
                "proof_engine.lean_graph._live_entity_manifest",
                return_value=(Path("gate.json"), {}),
            ),
            patch(
                "proof_engine.lean_graph.validate_atomicity_attestation",
                return_value=attestation,
            ),
        ):
            with self.assertRaisesRegex(ValidationError, "same identity"):
                _validate_kernelization_actor_review(
                    paths,
                    config,
                    entity_id="ENT",
                    agent_id="reviewer-stable",
                )
            assurance = _validate_kernelization_actor_review(
                paths,
                config,
                entity_id="ENT",
                agent_id="implementer-stable",
            )
        self.assertEqual(
            assurance["independent_review"], "declared-recorded"
        )

        with (
            patch("proof_engine.lean_graph._load_config", return_value=config),
            patch(
                "proof_engine.lean_graph._validate_kernelization_actor_review",
                side_effect=ValidationError("same identity"),
            ),
            patch(
                "proof_engine.lean_graph._cached_preflight_build_target"
            ) as cached_preflight,
            patch(
                "proof_engine.lean_graph._run_claim_scoped_build_transaction"
            ) as run_transaction,
        ):
            with self.assertRaisesRegex(ValidationError, "same identity"):
                prepare_lean_entity_build(
                    paths,
                    entity_id="ENT",
                    agent_id="reviewer-stable",
                )
        cached_preflight.assert_not_called()
        run_transaction.assert_not_called()

    def test_review_opt_out_allows_normal_kernelization_preflight(self) -> None:
        paths = SimpleNamespace(
            config={
                "policy": {
                    "independent_review_policy": {
                        "enabled": False,
                        "reason": "legacy project has no separate review actor",
                    }
                }
            },
            lock=Path("registry.lock"),
        )
        config = SimpleNamespace()
        expected = ({"agent_id": "implementer"}, "report", "entity", {"source"})
        with (
            patch("proof_engine.lean_graph._load_config", return_value=config),
            patch(
                "proof_engine.lean_graph._live_entity_manifest",
                return_value=(Path("gate.json"), {}),
            ),
            patch(
                "proof_engine.lean_graph.validate_atomicity_attestation"
            ) as validate_attestation,
            patch("proof_engine.lean_graph._load_entity_claims", return_value={}),
            patch(
                "proof_engine.lean_graph._run_claim_scoped_build_transaction",
                return_value=expected,
            ) as run_transaction,
        ):
            actual = prepare_lean_entity_build(
                paths,
                entity_id="ENT",
                agent_id="implementer",
            )
        self.assertEqual(actual, expected)
        validate_attestation.assert_not_called()
        run_transaction.assert_called_once()

    def test_cli_reports_reviewer_release_after_strict_attestation(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            root = Path(raw)
            manifest = root / "gate.json"
            manifest.write_bytes(canonical_bytes({"gate_kind": "atomic"}))
            args = SimpleNamespace(
                entity="ENT",
                agent_id="reviewer-alpha",
                reviewer="reviewer-alpha",
                fresh_agent_simulation="fresh review",
                failure_probe="failure probe",
                black_box_audit="black box audit",
            )
            paths = SimpleNamespace(
                config={
                    "policy": {
                        "independent_review_policy": {"enabled": True}
                    }
                },
                lock=root / "lock.json",
            )
            with (
                patch("proof_engine.cli._project", return_value=paths),
                patch(
                    "proof_engine.cli._load_config",
                    return_value=SimpleNamespace(gate_manifest_name="gate.json"),
                ),
                patch(
                    "proof_engine.cli._entity_unit_dir_from_manifest",
                    return_value=root,
                ),
                patch(
                    "proof_engine.cli.validate_atomicity_review_is_affirmative"
                ),
                patch(
                    "proof_engine.cli.build_atomicity_attestation",
                    return_value={"reviewer": "reviewer-alpha"},
                ),
                patch(
                    "proof_engine.cli.publish_lean_entity_attestation",
                    return_value={
                        "released_for_correction_resolution": False,
                        "released_after_independent_review": True,
                        "released_while_waiting_for_dependencies": False,
                        "advanced": False,
                        "mode": "review",
                        "blockers": [],
                        "continuation_owner_agent_id": None,
                    },
                ),
            ):
                output = io.StringIO()
                with redirect_stdout(output):
                    self.assertEqual(_cmd_lean_attest(args), 0)
        rendered = output.getvalue()
        self.assertIn("OWNER-RELEASED ENT", rendered)
        self.assertNotIn("OWNER-RETAINED", rendered)

    def test_kernel_bridge_uses_actual_direct_lean_dependencies(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            root = Path(raw)
            install_project(root, project_id="strict-root-assembly")
            engine_dir = root / ".proof-engine"
            graph_path = engine_dir / "data" / "graph.json"
            graph = load_json(graph_path)
            root_claim = graph["claims"][0]
            target_claim = graph["claims"][1]
            intermediate_claim = {
                **target_claim,
                "id": "CLAIM-INTERMEDIATE",
                "title": "Kernel-produced intermediate",
                "kind": "intermediate",
            }
            final_edge = graph["edges"][0]
            final_edge["inputs"] = ["CLAIM-INTERMEDIATE"]
            producer_edge = {
                **final_edge,
                "id": "EDGE-PRODUCER",
                "title": "Produce the exact intermediate",
                "inputs": [root_claim["id"]],
                "output": intermediate_claim["id"],
                "workspace": ".proof-engine/workspaces/EDGE-PRODUCER",
                "evidence": {
                    key: list(value)
                    for key, value in final_edge["evidence"].items()
                },
            }
            graph["claims"] = [root_claim, intermediate_claim, target_claim]
            graph["edges"] = [producer_edge, final_edge]
            graph_path.write_bytes(canonical_bytes(graph))

            (root / "definition-source.md").write_text(
                "Let X be the exact carrier.\n"
                "The complete input inventory is X.\n",
                encoding="utf-8",
            )
            usages = [
                {
                    "definition_id": "DEF-INPUTS",
                    "role": "complete input inventory",
                    "transport": "identical",
                    "note": "The edge consumes exactly this sealed input surface.",
                },
                {
                    "definition_id": "DEF-X",
                    "role": "exact carrier",
                    "transport": "identical",
                    "note": "The carrier is unchanged across the kernel chain.",
                },
            ]
            definition_manifest = {
                "schema_version": 1,
                "definitions": [
                    {
                        "id": "DEF-INPUTS",
                        "symbol": "INPUTS",
                        "namespace": "strict-root-assembly",
                        "kind": "input-inventory",
                        "definition": "The complete input surface is X.",
                        "domain": "definition ids",
                        "codomain": "complete dependency closure",
                        "quantifier_order": [],
                        "dependencies": ["DEF-X"],
                        "aliases": [],
                        "normalization": "not-applicable",
                        "sign": "not-applicable",
                        "endpoints": "not-applicable",
                        "multiplicity": "each definition occurs once",
                        "source_anchors": [
                            {
                                "path": "definition-source.md",
                                "text": "The complete input inventory is X.",
                                "locator": "line 2",
                                "occurrence_count": 1,
                            }
                        ],
                    },
                    {
                        "id": "DEF-X",
                        "symbol": "X",
                        "namespace": "strict-root-assembly",
                        "kind": "carrier",
                        "definition": "The exact carrier.",
                        "domain": "declared carrier",
                        "codomain": "declared carrier",
                        "quantifier_order": ["fix X before every proof edge"],
                        "dependencies": [],
                        "aliases": [],
                        "normalization": "exact",
                        "sign": "not-applicable",
                        "endpoints": "not-applicable",
                        "multiplicity": "one carrier",
                        "source_anchors": [
                            {
                                "path": "definition-source.md",
                                "text": "Let X be the exact carrier.",
                                "locator": "line 1",
                                "occurrence_count": 1,
                            }
                        ],
                    },
                ],
                "contracts": [
                    {
                        "id": "DEFCON-EDGE-PRODUCER",
                        "consumer_type": "edge",
                        "consumer_id": "EDGE-PRODUCER",
                        "inventory_definition_id": "DEF-INPUTS",
                        "usages": usages,
                    },
                    {
                        "id": "DEFCON-EDGE-TARGET",
                        "consumer_type": "edge",
                        "consumer_id": "EDGE-TARGET",
                        "inventory_definition_id": "DEF-INPUTS",
                        "usages": usages,
                    },
                ],
            }
            definition_manifest_path = root / "definitions-import.json"
            definition_manifest_path.write_bytes(
                canonical_bytes(definition_manifest)
            )
            self.assertEqual(
                cli_main(
                    [
                        "--project",
                        str(root),
                        "definition",
                        "import",
                        "--manifest",
                        "definitions-import.json",
                    ]
                ),
                0,
            )

            plan_lock_path = root / "plan-lock.json"
            plan_lock_path.write_bytes(canonical_bytes({"schema_version": 1}))
            manifest_dir = root / "lean"
            manifest_dir.mkdir()
            producer_manifest_path = manifest_dir / "prod.json"
            output_manifest_path = manifest_dir / "out.json"
            producer_manifest = {"entity_id": "PROD", "dependencies": []}
            output_manifest = {
                "entity_id": "OUT",
                "dependencies": [{"entity_id": "PROD"}],
            }
            producer_manifest_path.write_bytes(canonical_bytes(producer_manifest))
            output_manifest_path.write_bytes(canonical_bytes(output_manifest))

            receipt_dir = root / "receipts"
            receipt_dir.mkdir()
            producer_receipt_path = receipt_dir / "prod.json"
            output_receipt_path = receipt_dir / "out.json"
            producer_receipt = {
                "entity_id": "PROD",
                "close_declaration": "Demo.prod",
                "verified_by": "producer-owner",
            }
            output_receipt = {
                "entity_id": "OUT",
                "close_declaration": "Demo.out",
                "verified_by": "output-owner",
            }
            producer_receipt_path.write_bytes(canonical_bytes(producer_receipt))
            output_receipt_path.write_bytes(canonical_bytes(output_receipt))

            lock = {
                "plan_sha256": "plan",
                "root_entities": ["OUT"],
                "manifests": {
                    "lean/out.json": sha256_file(output_manifest_path),
                    "lean/prod.json": sha256_file(producer_manifest_path),
                },
                "entity_contracts": {
                    "OUT": {
                        "manifest": "lean/out.json",
                        "manifest_sha256": sha256_file(output_manifest_path),
                        "depends_on": ["PROD"],
                        "close_declaration": "Demo.out",
                    },
                    "PROD": {
                        "manifest": "lean/prod.json",
                        "manifest_sha256": sha256_file(producer_manifest_path),
                        "depends_on": [],
                        "close_declaration": "Demo.prod",
                    },
                },
            }
            statuses = {
                "OUT": {
                    "state": "kernel-only",
                    "close_declaration": "Demo.out",
                    "kernel_evidence": {
                        "receipt_path": "receipts/out.json",
                        "receipt_sha256": sha256_file(output_receipt_path),
                        "check_id": "CHECK-FORMAL",
                    },
                },
                "PROD": {
                    "state": "kernel-only",
                    "close_declaration": "Demo.prod",
                    "kernel_evidence": {
                        "receipt_path": "receipts/prod.json",
                        "receipt_sha256": sha256_file(producer_receipt_path),
                        "check_id": "CHECK-PROD",
                    },
                },
            }
            producer_edge["status"] = "earned"
            producer_edge["kernel_chain"] = {
                "entity_id": "PROD",
                "output_declaration": "Demo.prod",
            }
            final_edge["status"] = "candidate"
            edge = final_edge
            semantic_interface = {
                "endpoint_fqn": "Demo.out",
                "expected_type_fqn": "Demo.Output",
                "input_claims": [
                    {
                        "claim_id": intermediate_claim["id"],
                        "mode": "proved-producer",
                        "producer_edge_id": producer_edge["id"],
                        "producer_entity_id": "PROD",
                        "declaration_fqn": "Demo.prod",
                        "expected_type_fqn": "Demo.Producer",
                    }
                ],
            }
            paths = SimpleNamespace(root=root, engine_dir=engine_dir)
            validate_definition_registry(
                root,
                load_json(engine_dir / "data" / "definitions.json"),
                graph=graph,
                routes={},
                references={},
                checks={},
                policy=load_json(engine_dir / "config.json")["policy"],
                prospective_edge=edge["id"],
            )
            config = SimpleNamespace(plan_lock_path=plan_lock_path)
            focused_report = SimpleNamespace(errors=[])

            patches = [
                patch("proof_engine.lean_graph._load_config", return_value=config),
                patch("proof_engine.lean_graph._load_plan_lock", return_value=lock),
                patch(
                    "proof_engine.lean_graph._live_root_reachable_entity_ids",
                    return_value={"OUT", "PROD"},
                ),
                patch(
                    "proof_engine.lean_graph._locked_entity_closure",
                    return_value=["OUT", "PROD"],
                ),
                patch(
                    "proof_engine.lean_graph._live_entity_manifest_index",
                    return_value={
                        "OUT": (output_manifest_path, output_manifest),
                        "PROD": (producer_manifest_path, producer_manifest),
                    },
                ),
                patch(
                    "proof_engine.lean_graph._load_entity_status",
                    return_value=statuses,
                ),
                patch(
                    "proof_engine.lean_graph._effective_kernel_only_entities",
                    return_value={"OUT", "PROD"},
                ),
                patch(
                    "proof_engine.lean_graph._operational_kernel_evidence_error",
                    return_value=None,
                ),
                patch(
                    "proof_engine.lean_graph._lean_review_assurance",
                    return_value={
                        "label": (
                            "machine-verified-declared-independent-review-recorded"
                        )
                    },
                ),
            ]
            started = [item.start() for item in patches]
            self.addCleanup(lambda: [item.stop() for item in reversed(patches)])
            del started
            with patch(
                "proof_engine.lean_graph.entity_build_target",
                return_value=(
                    focused_report,
                    {"derived_dependencies": ["PROD"]},
                    set(),
                ),
            ):
                contract = build_graph_kernel_composition_contract(
                    paths,
                    graph=graph,
                    edge=edge,
                    entity_id="OUT",
                    formalization_check_id="CHECK-FORMAL",
                    semantic_interface=semantic_interface,
                )
            self.assertEqual(
                contract["actual_consumed_dependency_entity_ids"], ["PROD"]
            )
            self.assertEqual(
                contract["direct_dependency_entity_ids"], ["PROD"]
            )
            self.assertEqual(
                contract["input_claims"][0]["producer_entity_id"], "PROD"
            )
            self.assertEqual(
                contract["input_claims"][0]["producer_edge_id"],
                producer_edge["id"],
            )
            self.assertTrue(contract["assembly_root"])

            edge["kernel_chain"] = contract
            edge["status"] = "earned"
            edge["earned_at"] = "2026-10-23T00:00:00+00:00"
            edge["evidence"] = {"checks": ["CHECK-FORMAL"]}
            check = {
                "id": "CHECK-FORMAL",
                "kind": "formalization",
                "command": ["synthetic-formalization"],
                "cwd": ".",
                "required_exit_code": 0,
            }
            check_receipt = CheckReceipt(
                check_id="CHECK-FORMAL",
                command=check["command"],
                cwd=".",
                started_at="2026-10-23T00:00:00+00:00",
                finished_at="2026-10-23T00:00:01+00:00",
                exit_code=0,
                stdout_sha256="0" * 64,
                stderr_sha256="1" * 64,
                stdout_tail="",
                stderr_tail="",
            )
            transition_receipt_path = (
                engine_dir / "transitions" / "receipts" / "E.json"
            )
            transition_receipt_path.parent.mkdir(parents=True, exist_ok=True)
            transition_receipt = {
                "schema_version": 1,
                "kind": "earned-transition-receipt",
                "edge_id": edge["id"],
                "earned_at": edge["earned_at"],
                "earned_edge_contract_sha256": edge_review_contract_sha256(edge),
                "machine_check_receipts": [check_receipt.as_json()],
                "required_machine_check_ids": ["CHECK-FORMAL"],
                "machine_check_contract_sha256s": {
                    "CHECK-FORMAL": sha256_json(check)
                },
                "positive_assertion_evidence_sha256": None,
                "assurance": {"machine_verification": "verified"},
                "kernel_composition": contract,
            }
            transition_receipt_path.write_bytes(
                canonical_bytes(transition_receipt)
            )
            edge["transition_receipt"] = "transitions/receipts/E.json"
            edge["transition_receipt_sha256"] = sha256_file(
                transition_receipt_path
            )
            self.assertEqual(
                _validate_earned_transition_receipts(
                    paths,
                    graph=graph,
                    checks={"CHECK-FORMAL": check},
                    kernel_composition_by_edge={edge["id"]: contract},
                    required=False,
                ),
                {edge["id"]},
            )

            with patch(
                "proof_engine.lean_graph.entity_build_target",
                return_value=(
                    focused_report,
                    {"derived_dependencies": []},
                    set(),
                ),
            ):
                with self.assertRaisesRegex(
                    ValidationError, "does not consume its exact planned producer"
                ):
                    build_graph_kernel_composition_contract(
                        paths,
                        graph=graph,
                        edge=edge,
                        entity_id="OUT",
                        formalization_check_id="CHECK-FORMAL",
                        semantic_interface=semantic_interface,
                    )

    def test_strict_kernel_composition_rejects_opaque_root_hypotheses(
        self,
    ) -> None:
        for root_role in ("declared-problem", "explicit-hypothesis"):
            with self.subTest(root_role=root_role), tempfile.TemporaryDirectory() as raw:
                root = Path(raw)
                install_project(root, project_id=f"opaque-root-{root_role}")
                paths = ProjectPaths.discover(root)
                engine = root / ".proof-engine"
                graph = load_json(engine / "data" / "graph.json")
                edge = graph["edges"][0]
                root_claim = graph["claims"][0]
                root_claim["root_role"] = root_role

                manifest_path = root / "out.json"
                manifest = {"entity_id": "OUT", "dependencies": []}
                manifest_path.write_bytes(canonical_bytes(manifest))
                kernel_receipt_path = root / "out-kernel-receipt.json"
                kernel_receipt_path.write_bytes(
                    canonical_bytes(
                        {
                            "entity_id": "OUT",
                            "close_declaration": "Demo.out",
                            "verified_by": "implementation-owner",
                        }
                    )
                )
                plan_lock_path = root / "plan-lock.json"
                plan_lock_path.write_bytes(canonical_bytes({"schema_version": 1}))
                lock = {
                    "plan_sha256": "opaque-root-plan",
                    "root_entities": ["OUT"],
                    "manifests": {
                        "out.json": sha256_file(manifest_path),
                    },
                    "entity_contracts": {
                        "OUT": {
                            "manifest": "out.json",
                            "manifest_sha256": sha256_file(manifest_path),
                            "depends_on": [],
                            "close_declaration": "Demo.out",
                        }
                    },
                }
                statuses = {
                    "OUT": {
                        "state": "kernel-only",
                        "close_declaration": "Demo.out",
                        "kernel_evidence": {
                            "receipt_path": "out-kernel-receipt.json",
                            "receipt_sha256": sha256_file(kernel_receipt_path),
                            "check_id": "CHECK-FORMAL",
                        },
                    }
                }
                semantic_interface = {
                    "endpoint_fqn": "Demo.out",
                    "expected_type_fqn": "Demo.Output",
                    "input_claims": [
                        {
                            "claim_id": root_claim["id"],
                            "mode": "root-hypothesis",
                            "axiom_fqn": "Demo.opaqueRoot",
                            "expected_type_fqn": "Demo.RootType",
                        }
                    ],
                }
                lean_config = SimpleNamespace(plan_lock_path=plan_lock_path)
                patches = [
                    patch(
                        "proof_engine.lean_graph._load_config",
                        return_value=lean_config,
                    ),
                    patch(
                        "proof_engine.lean_graph._load_plan_lock",
                        return_value=lock,
                    ),
                    patch(
                        "proof_engine.lean_graph._live_root_reachable_entity_ids",
                        return_value={"OUT"},
                    ),
                    patch(
                        "proof_engine.lean_graph._locked_entity_closure",
                        return_value=["OUT"],
                    ),
                    patch(
                        "proof_engine.lean_graph._live_entity_manifest_index",
                        return_value={"OUT": (manifest_path, manifest)},
                    ),
                    patch(
                        "proof_engine.lean_graph._load_entity_status",
                        return_value=statuses,
                    ),
                    patch(
                        "proof_engine.lean_graph._effective_kernel_only_entities",
                        return_value={"OUT"},
                    ),
                    patch(
                        "proof_engine.lean_graph._operational_kernel_evidence_error",
                        return_value=None,
                    ),
                    patch(
                        "proof_engine.lean_graph._lean_review_assurance",
                        return_value={
                            "label": (
                                "machine-verified-declared-independent-review-recorded"
                            )
                        },
                    ),
                    patch(
                        "proof_engine.lean_graph.entity_build_target",
                        return_value=(
                            SimpleNamespace(errors=[]),
                            {"derived_dependencies": []},
                            set(),
                        ),
                    ),
                ]
                for item in patches:
                    item.start()
                try:
                    with self.assertRaisesRegex(
                        ValidationError,
                        "cannot consume opaque root-hypothesis inputs",
                    ):
                        build_graph_kernel_composition_contract(
                            paths,
                            graph=graph,
                            edge=edge,
                            entity_id="OUT",
                            formalization_check_id="CHECK-FORMAL",
                            semantic_interface=semantic_interface,
                        )
                finally:
                    for item in reversed(patches):
                        item.stop()

                legacy_contract = {
                    "schema_version": 1,
                    "entity_id": "OUT",
                    "assembly_root": True,
                    "input_claims": [
                        {
                            "claim_id": root_claim["id"],
                            "mode": "root-hypothesis",
                            "root_role": root_role,
                            "axiom_fqn": "Demo.opaqueRoot",
                            "expected_type_fqn": "Demo.RootType",
                        }
                    ],
                }
                edge["status"] = "earned"
                transition_receipt_path = (
                    engine / "transitions" / "receipts" / "opaque-root.json"
                )
                transition_receipt_path.parent.mkdir(parents=True, exist_ok=True)
                transition_receipt_path.write_bytes(
                    canonical_bytes(
                        {
                            "schema_version": 1,
                            "kind": "earned-transition-receipt",
                            "edge_id": edge["id"],
                            "kernel_composition": legacy_contract,
                        }
                    )
                )
                edge["transition_receipt"] = (
                    "transitions/receipts/opaque-root.json"
                )
                edge["transition_receipt_sha256"] = sha256_file(
                    transition_receipt_path
                )
                with self.assertRaisesRegex(
                    ValidationError,
                    "cannot consume opaque root-hypothesis inputs",
                ):
                    _validate_earned_transition_receipts(
                        paths,
                        graph=graph,
                        checks={},
                        kernel_composition_by_edge={edge["id"]: legacy_contract},
                        required=True,
                    )

    def test_default_strict_two_edge_transition_closes_kernel_root(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            root = Path(raw)
            install_project(root, project_id="strict-transition")
            paths = ProjectPaths.discover(root)
            engine = root / ".proof-engine"
            graph_path = engine / "data" / "graph.json"
            graph = load_json(graph_path)
            root_claim = graph["claims"][0]
            target_claim = graph["claims"][1]
            intermediate_claim = {
                **target_claim,
                "id": "CLAIM-INTERMEDIATE",
                "title": "Kernel-produced intermediate",
                "kind": "intermediate",
            }
            final_edge = graph["edges"][0]
            final_edge["inputs"] = [intermediate_claim["id"]]
            final_edge.setdefault("requirements", {})["references"] = False
            producer_edge = {
                **final_edge,
                "id": "EDGE-PRODUCER",
                "title": "Produce the intermediate",
                "inputs": [root_claim["id"]],
                "output": intermediate_claim["id"],
                "workspace": ".proof-engine/workspaces/EDGE-PRODUCER",
                "requirements": {
                    **final_edge["requirements"],
                    "references": False,
                },
                "evidence": {
                    key: list(value)
                    for key, value in final_edge["evidence"].items()
                },
            }
            root_claim["root_role"] = "proved-import"
            root_claim["proved_import"] = {
                "entity_id": "FOUNDATION",
                "close_declaration": "Demo.foundation",
            }
            graph["claims"] = [root_claim, intermediate_claim, target_claim]
            graph["edges"] = [producer_edge, final_edge]
            graph_path.write_bytes(canonical_bytes(graph))

            def write_text(relative: str, text: str) -> None:
                path = root / relative
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text, encoding="utf-8")

            for relative, text in {
                "root-statement.txt": "The imported foundation theorem holds.\n",
                "producer-statement.txt": "The exact intermediate theorem holds.\n",
                "target-statement.txt": "The exact target theorem holds.\n",
                "producer-proof.txt": "producer proof object\n",
                "target-proof.txt": "target proof object\n",
                "source.tex": "canonical synthetic source\n",
                "producer-strength.md": "exact producer implication\n",
                "target-strength.md": "exact target implication\n",
                "producer-scope.md": "producer scope review\n",
                "target-scope.md": "target scope review\n",
                "producer-resource.md": "producer resource use\n",
                "target-resource.md": "target resource use\n",
                "producer-route.md": "producer route\n",
                "target-route.md": "target route\n",
                "definition-source.md": (
                    "Let X be the exact carrier.\n"
                    "The complete input inventory is X.\n"
                ),
                "LeanProof/Interface.lean": "namespace Demo\nend Demo\n",
                "LeanProof/Proof.lean": "namespace Demo\nend Demo\n",
                "LeanKernel/Foundation.lean": (
                    "namespace Demo\n"
                    "def Foundation : Prop := True\n"
                    "theorem foundation : Foundation := by trivial\n"
                    "end Demo\n"
                ),
                "LeanKernel/Producer.lean": (
                    "import LeanKernel.Foundation\n"
                    "namespace Demo\n"
                    "def Producer : Prop := Foundation\n"
                    "theorem prod : Producer := by exact foundation\n"
                    "end Demo\n"
                ),
                "LeanKernel/Output.lean": (
                    "import LeanKernel.Producer\n"
                    "namespace Demo\n"
                    "def Output : Prop := Producer\n"
                    "theorem out : Output := by exact prod\n"
                    "end Demo\n"
                ),
                "check-root.py": "print('ROOT-CHECK-PASS')\n",
                "check-producer.py": "print('PRODUCER-CHECK-PASS')\n",
                "check-target.py": "print('TARGET-CHECK-PASS')\n",
            }.items():
                write_text(relative, text)

            def pin(relative: str) -> dict[str, str]:
                return {
                    "path": relative,
                    "sha256": sha256_file(root / relative),
                }

            root_subject_sha = assertion_subject_sha256(root_claim)
            root_binding = {
                "schema_version": 1,
                "subject_sha256": root_subject_sha,
                "statement": pin("root-statement.txt"),
                "check_ids": ["CHECK-ROOT"],
                "reference_ids": [],
                "type_contract": {
                    "object": "imported foundation theorem",
                    "scope": "exact root claim",
                    "normalization": "Demo canonical",
                    "quantifiers": "the declared foundation variables",
                    "conclusion": "The imported foundation theorem holds.",
                },
            }
            (root / "root-binding.json").write_bytes(canonical_bytes(root_binding))

            def write_semantic_manifest(
                *,
                edge: dict[str, object],
                check_id: str,
                check_ids: list[str] | None = None,
                statement_path: str,
                endpoint_fqn: str,
                expected_type_fqn: str,
                input_claims: list[dict[str, str]],
                output_claim_id: str,
                manifest_path: str,
            ) -> None:
                subject_sha = assertion_subject_sha256(
                    _positive_edge_assertion_subject(edge)
                )
                payload = {
                    "schema_version": 1,
                    "subject_sha256": subject_sha,
                    "statement": pin(statement_path),
                    "check_ids": check_ids or [check_id],
                    "reference_ids": [],
                    "type_contract": {
                        "object": edge["id"],
                        "scope": "exact graph edge",
                        "normalization": "Demo canonical",
                        "quantifiers": "the exact interface variables",
                        "conclusion": (
                            root / statement_path
                        ).read_text(encoding="utf-8").strip(),
                    },
                    "semantic_interface": {
                        "kind": "lean-endpoint",
                        "interface_owner": "strict-transition-fixture",
                        "sealed_at": "2026-10-23T00:00:00Z",
                        "output_claim_id": output_claim_id,
                        "interface": pin("LeanProof/Interface.lean"),
                        "implementation": pin("LeanProof/Proof.lean"),
                        "interface_module": "Demo.Interface",
                        "proof_module": "Demo.Proof",
                        "endpoint_fqn": endpoint_fqn,
                        "expected_type_fqn": expected_type_fqn,
                        "lean_root": "LeanProof",
                        "timeout_seconds": 30,
                        "input_claims": input_claims,
                        "reference_axioms": [],
                    },
                }
                (root / manifest_path).write_bytes(canonical_bytes(payload))

            write_semantic_manifest(
                edge=producer_edge,
                check_id="CHECK-PRODUCER",
                check_ids=["CHECK-PRODUCER", "CHECK-ROOT"],
                statement_path="producer-statement.txt",
                endpoint_fqn="Demo.prod",
                expected_type_fqn="Demo.Producer",
                input_claims=[
                    {
                        "claim_id": root_claim["id"],
                        "mode": "proved-producer",
                        "producer_entity_id": "FOUNDATION",
                        "declaration_fqn": "Demo.foundation",
                        "expected_type_fqn": "Demo.Foundation",
                    }
                ],
                output_claim_id=intermediate_claim["id"],
                manifest_path="producer-semantic.json",
            )
            write_semantic_manifest(
                edge=final_edge,
                check_id="CHECK-TARGET",
                statement_path="target-statement.txt",
                endpoint_fqn="Demo.out",
                expected_type_fqn="Demo.Output",
                input_claims=[
                    {
                        "claim_id": intermediate_claim["id"],
                        "mode": "proved-producer",
                        "producer_edge_id": producer_edge["id"],
                        "producer_entity_id": "PROD",
                        "declaration_fqn": "Demo.prod",
                        "expected_type_fqn": "Demo.Producer",
                    }
                ],
                output_claim_id=target_claim["id"],
                manifest_path="target-semantic.json",
            )

            common = ["--project", str(root)]

            def run(*parts: str) -> None:
                self.assertEqual(cli_main([*common, *parts]), 0, parts)

            run(
                "edge",
                "activate",
                producer_edge["id"],
                "--owner",
                "producer-implementer",
            )
            run(
                "edge",
                "activate",
                final_edge["id"],
                "--owner",
                "target-implementer",
            )
            run(
                "checker",
                "register",
                "CHECK-ROOT",
                "--edge",
                producer_edge["id"],
                "--kind",
                "script",
                "--input",
                "check-root.py",
                "--input",
                "root-statement.txt",
                "--input",
                "root-binding.json",
                "--input",
                "producer-statement.txt",
                "--input",
                "producer-semantic.json",
                "--required-stdout-regex",
                "ROOT-CHECK-PASS",
                "--command",
                sys.executable,
                "check-root.py",
            )
            for suffix, edge_id, check_id, script, statement, semantic, marker in (
                (
                    "producer",
                    producer_edge["id"],
                    "CHECK-PRODUCER",
                    "check-producer.py",
                    "producer-statement.txt",
                    "producer-semantic.json",
                    "PRODUCER-CHECK-PASS",
                ),
                (
                    "target",
                    final_edge["id"],
                    "CHECK-TARGET",
                    "check-target.py",
                    "target-statement.txt",
                    "target-semantic.json",
                    "TARGET-CHECK-PASS",
                ),
            ):
                run(
                    "checker",
                    "register",
                    check_id,
                    "--edge",
                    edge_id,
                    "--kind",
                    "formalization",
                    "--input",
                    script,
                    "--input",
                    statement,
                    "--input",
                    f"{suffix}-proof.txt",
                    "--input",
                    "source.tex",
                    "--input",
                    "LeanProof/Interface.lean",
                    "--input",
                    "LeanProof/Proof.lean",
                    "--input",
                    (
                        "LeanKernel/Producer.lean"
                        if suffix == "target"
                        else "LeanKernel/Foundation.lean"
                    ),
                    "--input",
                    (
                        "LeanKernel/Output.lean"
                        if suffix == "target"
                        else "LeanKernel/Producer.lean"
                    ),
                    "--input",
                    semantic,
                    "--semantic-interface-manifest",
                    semantic,
                    "--required-stdout-regex",
                    marker,
                    "--command",
                    sys.executable,
                    script,
                )
                run(
                    "binding",
                    "add",
                    f"BIND-{suffix.upper()}",
                    "--edge",
                    edge_id,
                    "--object",
                    f"{suffix}-proof.txt",
                    "--statement",
                    statement,
                    "--source",
                    "source.tex",
                    "--check",
                    check_id,
                )
                if suffix == "producer":
                    run(
                        "binding",
                        "add-check",
                        "BIND-PRODUCER",
                        "--check",
                        "CHECK-ROOT",
                    )
                run(
                    "strength",
                    "add",
                    f"STRENGTH-{suffix.upper()}",
                    "--edge",
                    edge_id,
                    "--evidence",
                    f"{suffix}-strength.md",
                )
                run(
                    "scope",
                    "approve",
                    f"SCOPE-{suffix.upper()}",
                    "--edge",
                    edge_id,
                    "--reviewer",
                    f"{suffix}-scope-reviewer",
                    *(["--allow-direct-target"] if suffix == "target" else []),
                    "--evidence",
                    f"{suffix}-scope.md",
                )
                run(
                    "resource",
                    "add",
                    f"RESOURCE-{suffix.upper()}",
                    "--kind",
                    "proof-budget",
                    "--capacity",
                    "1",
                )
                run(
                    "resource",
                    "consume",
                    f"USE-{suffix.upper()}",
                    "--edge",
                    edge_id,
                    "--resource",
                    f"RESOURCE-{suffix.upper()}",
                    "--amount",
                    "1",
                    "--unique-key",
                    f"{suffix}-cell",
                    "--evidence",
                    f"{suffix}-resource.md",
                )
                run(
                    "route",
                    "register",
                    f"ROUTE-{suffix.upper()}",
                    "--edge",
                    edge_id,
                    "--status",
                    "active",
                    "--object",
                    f"{suffix} exact object",
                    "--transform",
                    f"{suffix} exact transform",
                    "--interface",
                    f"{suffix} formal interface",
                    "--failure",
                    "none identified",
                    "--evidence",
                    f"{suffix}-route.md",
                )

            usages = [
                {
                    "definition_id": "DEF-INPUTS",
                    "role": "complete input inventory",
                    "transport": "identical",
                    "note": "The consumer uses the sealed complete input surface.",
                },
                {
                    "definition_id": "DEF-X",
                    "role": "exact carrier",
                    "transport": "identical",
                    "note": "The carrier remains exact through this consumer.",
                },
            ]
            definition_manifest = {
                "schema_version": 1,
                "definitions": [
                    {
                        "id": "DEF-INPUTS",
                        "symbol": "INPUTS",
                        "namespace": "strict-transition",
                        "kind": "input-inventory",
                        "definition": "The complete input surface is X.",
                        "domain": "definition ids",
                        "codomain": "complete dependency closure",
                        "quantifier_order": [],
                        "dependencies": ["DEF-X"],
                        "aliases": [],
                        "normalization": "not-applicable",
                        "sign": "not-applicable",
                        "endpoints": "not-applicable",
                        "multiplicity": "each definition occurs once",
                        "source_anchors": [
                            {
                                "path": "definition-source.md",
                                "text": "The complete input inventory is X.",
                                "locator": "line 2",
                                "occurrence_count": 1,
                            }
                        ],
                    },
                    {
                        "id": "DEF-X",
                        "symbol": "X",
                        "namespace": "strict-transition",
                        "kind": "carrier",
                        "definition": "The exact carrier.",
                        "domain": "declared carrier",
                        "codomain": "declared carrier",
                        "quantifier_order": ["fix X before every proof edge"],
                        "dependencies": [],
                        "aliases": [],
                        "normalization": "exact",
                        "sign": "not-applicable",
                        "endpoints": "not-applicable",
                        "multiplicity": "one carrier",
                        "source_anchors": [
                            {
                                "path": "definition-source.md",
                                "text": "Let X be the exact carrier.",
                                "locator": "line 1",
                                "occurrence_count": 1,
                            }
                        ],
                    },
                ],
                "contracts": [
                    {
                        "id": "DEFCON-EDGE-PRODUCER",
                        "consumer_type": "edge",
                        "consumer_id": producer_edge["id"],
                        "inventory_definition_id": "DEF-INPUTS",
                        "usages": usages,
                    },
                    {
                        "id": "DEFCON-EDGE-TARGET",
                        "consumer_type": "edge",
                        "consumer_id": final_edge["id"],
                        "inventory_definition_id": "DEF-INPUTS",
                        "usages": usages,
                    },
                    {
                        "id": "DEFCON-ROUTE-PRODUCER",
                        "consumer_type": "route",
                        "consumer_id": "ROUTE-PRODUCER",
                        "inventory_definition_id": "DEF-INPUTS",
                        "usages": usages,
                    },
                    {
                        "id": "DEFCON-ROUTE-TARGET",
                        "consumer_type": "route",
                        "consumer_id": "ROUTE-TARGET",
                        "inventory_definition_id": "DEF-INPUTS",
                        "usages": usages,
                    },
                ],
            }
            (root / "definitions-import.json").write_bytes(
                canonical_bytes(definition_manifest)
            )
            run("definition", "import", "--manifest", "definitions-import.json")

            graph = load_json(graph_path)
            root_claim_live = next(
                claim for claim in graph["claims"] if claim["id"] == root_claim["id"]
            )
            root_claim_live["assertion_evidence"] = {
                "mode": "machine",
                "subject_sha256": root_subject_sha,
                "statement": pin("root-statement.txt"),
                "machine_binding_manifest": pin("root-binding.json"),
                "check_ids": ["CHECK-ROOT"],
                "reference_ids": [],
            }
            graph_path.write_bytes(canonical_bytes(graph))
            run(
                "edge",
                "assertion-machine",
                producer_edge["id"],
                "--statement",
                "producer-statement.txt",
                "--binding-manifest",
                "producer-semantic.json",
                "--check",
                "CHECK-PRODUCER",
                "--check",
                "CHECK-ROOT",
            )
            run(
                "edge",
                "assertion-machine",
                final_edge["id"],
                "--statement",
                "target-statement.txt",
                "--binding-manifest",
                "target-semantic.json",
                "--check",
                "CHECK-TARGET",
            )

            manifest_dir = root / "lean"
            manifest_dir.mkdir()
            receipt_dir = root / "kernel-receipts"
            receipt_dir.mkdir()
            entity_specs = {
                "FOUNDATION": ([], "Demo.foundation", "CHECK-ROOT"),
                "PROD": (["FOUNDATION"], "Demo.prod", "CHECK-PRODUCER"),
                "OUT": (["PROD"], "Demo.out", "CHECK-TARGET"),
            }
            manifests: dict[str, tuple[Path, dict[str, object]]] = {}
            statuses: dict[str, dict[str, object]] = {}
            contracts: dict[str, dict[str, object]] = {}
            frozen_manifest_hashes: dict[str, str] = {}
            for entity_id, (dependencies, declaration, check_id) in entity_specs.items():
                manifest_path = manifest_dir / f"{entity_id.lower()}.json"
                manifest = {
                    "entity_id": entity_id,
                    "dependencies": [
                        {"entity_id": dependency} for dependency in dependencies
                    ],
                }
                manifest_path.write_bytes(canonical_bytes(manifest))
                receipt_path = receipt_dir / f"{entity_id.lower()}.json"
                receipt_path.write_bytes(
                    canonical_bytes(
                        {
                            "entity_id": entity_id,
                            "close_declaration": declaration,
                            "verified_by": f"{entity_id.lower()}-verifier",
                        }
                    )
                )
                relative_manifest = manifest_path.relative_to(root).as_posix()
                manifests[entity_id] = (manifest_path, manifest)
                frozen_manifest_hashes[relative_manifest] = sha256_file(
                    manifest_path
                )
                contracts[entity_id] = {
                    "manifest": relative_manifest,
                    "manifest_sha256": sha256_file(manifest_path),
                    "depends_on": dependencies,
                    "close_declaration": declaration,
                }
                statuses[entity_id] = {
                    "state": "kernel-only",
                    "close_declaration": declaration,
                    "kernel_evidence": {
                        "receipt_path": receipt_path.relative_to(root).as_posix(),
                        "receipt_sha256": sha256_file(receipt_path),
                        "check_id": check_id,
                    },
                }
            plan_lock_path = root / "plan-lock.json"
            plan_lock_path.write_bytes(canonical_bytes({"schema_version": 1}))
            lock = {
                "plan_sha256": "strict-transition-plan",
                "root_entities": ["OUT"],
                "manifests": frozen_manifest_hashes,
                "entity_contracts": contracts,
            }
            lean_config = SimpleNamespace(plan_lock_path=plan_lock_path)

            def closure_for(
                _lock: dict[str, object], entity_id: str
            ) -> list[str]:
                if entity_id == "OUT":
                    return ["FOUNDATION", "OUT", "PROD"]
                if entity_id == "PROD":
                    return ["FOUNDATION", "PROD"]
                return ["FOUNDATION"]

            def focused_target(
                _paths: object, entity_id: str, **_kwargs: object
            ) -> tuple[SimpleNamespace, dict[str, object], set[str]]:
                declarations = []
                for module, relative in (
                    ("LeanKernel.Foundation", "LeanKernel/Foundation.lean"),
                    ("LeanKernel.Producer", "LeanKernel/Producer.lean"),
                    ("LeanKernel.Output", "LeanKernel/Output.lean"),
                ):
                    declarations.extend(
                        _declarations(
                            module,
                            relative,
                            (root / relative).read_text(encoding="utf-8"),
                            re.compile(r"(?:Foundation|Producer|Output)$"),
                        )
                    )
                direct, _ = _resolve_dependencies(declarations, {})
                producer_by_declaration = {
                    declaration: producer_entity_id
                    for producer_entity_id, (_, declaration, _) in entity_specs.items()
                }
                close_declaration = entity_specs[entity_id][1]
                derived_dependencies = sorted(
                    {
                        producer_by_declaration[dependency]
                        for dependency in direct.get(close_declaration, set())
                        if dependency in producer_by_declaration
                    }
                )
                return (
                    SimpleNamespace(errors=[]),
                    {
                        "derived_dependencies": derived_dependencies,
                    },
                    set(),
                )

            def foundation_probe(**kwargs: object) -> subprocess.CompletedProcess[str]:
                source = Path(kwargs["source_path"]).read_text(encoding="utf-8")
                declaration = (
                    "Demo.prod"
                    if "#print axioms Demo.prod" in source
                    else "Demo.out"
                )
                return subprocess.CompletedProcess(
                    [],
                    0,
                    f"'{declaration}' depends on axioms: []\n",
                    "",
                )

            patches = [
                patch("proof_engine.lean_graph._load_config", return_value=lean_config),
                patch("proof_engine.lean_graph._load_plan_lock", return_value=lock),
                patch(
                    "proof_engine.lean_graph._live_root_reachable_entity_ids",
                    return_value=set(entity_specs),
                ),
                patch(
                    "proof_engine.lean_graph._locked_entity_closure",
                    side_effect=closure_for,
                ),
                patch(
                    "proof_engine.lean_graph._live_entity_manifest_index",
                    return_value=manifests,
                ),
                patch(
                    "proof_engine.lean_graph._load_entity_status",
                    return_value=statuses,
                ),
                patch(
                    "proof_engine.lean_graph._effective_kernel_only_entities",
                    return_value=set(entity_specs),
                ),
                patch(
                    "proof_engine.lean_graph._operational_kernel_evidence_error",
                    return_value=None,
                ),
                patch(
                    "proof_engine.lean_graph._lean_review_assurance",
                    return_value={
                        "label": (
                            "machine-verified-declared-independent-review-recorded"
                        )
                    },
                ),
                patch(
                    "proof_engine.lean_graph.entity_build_target",
                    side_effect=focused_target,
                ),
                patch(
                    "proof_engine.gates.run_managed_lean_foundation_probe",
                    side_effect=foundation_probe,
                ),
            ]
            for item in patches:
                item.start()
            self.addCleanup(lambda: [item.stop() for item in reversed(patches)])

            def bind_review_and_transition(
                edge_id: str, entity_id: str, reviewer_id: str, artifact: str
            ) -> None:
                run("edge", "candidate", edge_id)
                run("edge", "kernel-bind", edge_id, "--entity-id", entity_id)
                live_graph = load_json(graph_path)
                live_edge = next(
                    row for row in live_graph["edges"] if row["id"] == edge_id
                )
                review_payload = {
                    "schema_version": 1,
                    "edge_id": edge_id,
                    "contract_sha256": edge_review_contract_sha256(live_edge),
                    "implementer_id": live_edge["candidate_implementer_id"],
                    "reviewer_id": reviewer_id,
                    "reviewed_at_utc": "2026-10-23T00:00:00+00:00",
                    "verdict": "accepts-current-contract",
                    "findings": [
                        "The exact edge, machine assertion, definitions, and "
                        "kernel composition contract were reviewed."
                    ],
                }
                (root / artifact).write_bytes(canonical_bytes(review_payload))
                run(
                    "edge",
                    "review",
                    edge_id,
                    "--reviewer-id",
                    reviewer_id,
                    "--artifact",
                    artifact,
                )
                pending = f".proof-engine/transitions/pending/{edge_id}.json"
                run("transition", "prepare", edge_id, "--output", pending)
                run("transition", "apply", pending)

            bind_review_and_transition(
                producer_edge["id"],
                "PROD",
                "producer-reviewer",
                "producer-review.json",
            )
            graph_after_producer = load_json(graph_path)
            live_target_edge = next(
                row
                for row in graph_after_producer["edges"]
                if row["id"] == final_edge["id"]
            )
            target_semantic_interface = load_json(root / "target-semantic.json")[
                "semantic_interface"
            ]
            parsed_contract = build_graph_kernel_composition_contract(
                paths,
                graph=graph_after_producer,
                edge=live_target_edge,
                entity_id="OUT",
                formalization_check_id="CHECK-TARGET",
                semantic_interface=target_semantic_interface,
            )
            self.assertEqual(
                parsed_contract["actual_consumed_dependency_entity_ids"],
                ["PROD"],
            )
            output_source = root / "LeanKernel" / "Output.lean"
            exact_output_source = output_source.read_text(encoding="utf-8")
            output_source.write_text(
                "import LeanKernel.Producer\n"
                "namespace Demo\n"
                "def Output : Prop := Producer\n"
                "theorem out : Output := by trivial\n"
                "end Demo\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(
                ValidationError, "does not consume its exact planned producer"
            ):
                build_graph_kernel_composition_contract(
                    paths,
                    graph=graph_after_producer,
                    edge=live_target_edge,
                    entity_id="OUT",
                    formalization_check_id="CHECK-TARGET",
                    semantic_interface=target_semantic_interface,
                )
            output_source.write_text(exact_output_source, encoding="utf-8")
            bind_review_and_transition(
                final_edge["id"],
                "OUT",
                "target-reviewer",
                "target-review.json",
            )

            closed_graph = load_json(graph_path)
            closed_target = next(
                row for row in closed_graph["edges"] if row["id"] == final_edge["id"]
            )
            self.assertEqual(closed_target["status"], "earned")
            receipt_path = engine / closed_target["transition_receipt"]
            receipt = load_json(receipt_path)
            self.assertTrue(receipt["target_closed_after"])
            self.assertTrue(receipt["kernel_composition"]["assembly_root"])
            self.assertEqual(
                receipt["kernel_composition"]["input_claims"][0][
                    "producer_edge_id"
                ],
                producer_edge["id"],
            )
            status = load_json(engine / "generated" / "status.json")
            self.assertTrue(status["target_closed"])
            self.assertEqual(
                status["assurance_label"],
                "machine-verified-declared-independent-review-recorded",
            )

    def test_receipt_ignores_unrelated_later_checks_but_not_edge_check_drift(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as raw:
            root = Path(raw)
            engine = root / ".proof-engine"
            receipt_path = engine / "transitions" / "receipts" / "E.json"
            receipt_path.parent.mkdir(parents=True)
            root_assertion = {"mode": "machine", "check_ids": ["C0"]}
            assertion = {"mode": "machine", "check_ids": ["C1"]}
            edge = {
                "id": "E",
                "inputs": ["R"],
                "output": "T",
                "status": "earned",
                "earned_at": "2026-10-23T00:00:00+00:00",
                "evidence": {"checks": ["C1"]},
                "assertion_evidence": assertion,
                "transition_receipt": "transitions/receipts/E.json",
            }
            graph = {
                "root_claim_ids": ["R"],
                "claims": [
                    {
                        "id": "R",
                        "kind": "root",
                        "assertion_evidence": root_assertion,
                    },
                    {"id": "T"},
                ],
                "edges": [edge],
            }
            checks = {
                "C0": {"id": "C0", "kind": "script", "command": ["root-ok"]},
                "C1": {"id": "C1", "kind": "script", "command": ["ok"]},
            }
            check_receipts = [
                CheckReceipt(
                    check_id=check_id,
                    command=checks[check_id]["command"],
                    cwd=".",
                    started_at="2026-10-23T00:00:00+00:00",
                    finished_at="2026-10-23T00:00:01+00:00",
                    exit_code=0,
                    stdout_sha256="0" * 64,
                    stderr_sha256="1" * 64,
                    stdout_tail="",
                    stderr_tail="",
                )
                for check_id in ("C0", "C1")
            ]
            receipt = {
                "schema_version": 1,
                "kind": "earned-transition-receipt",
                "edge_id": "E",
                "earned_at": edge["earned_at"],
                "earned_edge_contract_sha256": edge_review_contract_sha256(edge),
                "machine_check_receipts": [
                    check_receipt.as_json() for check_receipt in check_receipts
                ],
                "required_machine_check_ids": ["C0", "C1"],
                "machine_check_contract_sha256s": {
                    check_id: sha256_json(checks[check_id])
                    for check_id in ("C0", "C1")
                },
                "positive_assertion_evidence_sha256": sha256_json(assertion),
                "assurance": {"machine_verification": "verified"},
                "kernel_composition": None,
            }
            receipt_path.write_bytes(canonical_bytes(receipt))
            edge["transition_receipt_sha256"] = sha256_file(receipt_path)
            paths = SimpleNamespace(root=root, engine_dir=engine)

            validated = _validate_earned_transition_receipts(
                paths,
                graph=graph,
                checks={
                    **checks,
                    "C2": {"id": "C2", "kind": "script", "command": ["later"]},
                },
                kernel_composition_by_edge={},
                required=False,
            )
            self.assertEqual(validated, {"E"})

            pinned_receipt_sha256 = edge.pop("transition_receipt_sha256")
            self.assertEqual(
                _validate_earned_transition_receipts(
                    paths,
                    graph=graph,
                    checks=checks,
                    kernel_composition_by_edge={},
                    required=False,
                ),
                set(),
            )
            edge["transition_receipt_sha256"] = pinned_receipt_sha256

            with self.assertRaisesRegex(ValidationError, "contracts drifted"):
                _validate_earned_transition_receipts(
                    paths,
                    graph=graph,
                    checks={
                        **checks,
                        "C0": {
                            "id": "C0",
                            "kind": "script",
                            "command": ["root-changed"],
                        },
                    },
                    kernel_composition_by_edge={},
                    required=False,
                )

            with self.assertRaisesRegex(ValidationError, "contracts drifted"):
                _validate_earned_transition_receipts(
                    paths,
                    graph=graph,
                    checks={
                        "C0": checks["C0"],
                        "C1": {
                            "id": "C1",
                            "kind": "script",
                            "command": ["changed"],
                        },
                    },
                    kernel_composition_by_edge={},
                    required=False,
                )

            receipt["kernel_composition"] = {"entity_id": "STALE"}
            receipt_path.write_bytes(canonical_bytes(receipt))
            edge["transition_receipt_sha256"] = sha256_file(receipt_path)
            with self.assertRaisesRegex(
                ValidationError, "kernel composition drifted"
            ):
                _validate_earned_transition_receipts(
                    paths,
                    graph=graph,
                    checks=checks,
                    kernel_composition_by_edge={},
                    required=False,
                )

    def test_receipt_execution_contract_allows_declared_nonzero_success(self) -> None:
        with tempfile.TemporaryDirectory() as raw:
            root = Path(raw)
            engine = root / ".proof-engine"
            receipt_path = engine / "transitions" / "receipts" / "E.json"
            receipt_path.parent.mkdir(parents=True)
            check = {
                "id": "C1",
                "kind": "script",
                "command": ["expected"],
                "cwd": ".",
                "required_exit_code": 1,
            }
            edge = {
                "id": "E",
                "inputs": ["R"],
                "output": "T",
                "status": "earned",
                "earned_at": "2026-10-23T00:00:00+00:00",
                "evidence": {"checks": ["C1"]},
                "transition_receipt": "transitions/receipts/E.json",
            }
            graph = {
                "root_claim_ids": ["R"],
                "claims": [{"id": "R", "kind": "root"}, {"id": "T"}],
                "edges": [edge],
            }
            check_receipt = CheckReceipt(
                check_id="C1",
                command=["expected"],
                cwd=".",
                started_at="2026-10-23T00:00:00+00:00",
                finished_at="2026-10-23T00:00:01+00:00",
                exit_code=1,
                stdout_sha256="0" * 64,
                stderr_sha256="1" * 64,
                stdout_tail="",
                stderr_tail="",
            )
            receipt = {
                "schema_version": 1,
                "kind": "earned-transition-receipt",
                "edge_id": "E",
                "earned_at": edge["earned_at"],
                "earned_edge_contract_sha256": edge_review_contract_sha256(edge),
                "machine_check_receipts": [check_receipt.as_json()],
                "required_machine_check_ids": ["C1"],
                "machine_check_contract_sha256s": {"C1": sha256_json(check)},
                "positive_assertion_evidence_sha256": None,
                "assurance": {"machine_verification": "verified"},
                "kernel_composition": None,
            }
            receipt_path.write_bytes(canonical_bytes(receipt))
            edge["transition_receipt_sha256"] = sha256_file(receipt_path)
            paths = SimpleNamespace(root=root, engine_dir=engine)

            self.assertEqual(
                _validate_earned_transition_receipts(
                    paths,
                    graph=graph,
                    checks={"C1": check},
                    kernel_composition_by_edge={},
                    required=False,
                ),
                {"E"},
            )

            receipt["machine_check_receipts"][0]["command"] = ["different"]
            receipt_path.write_bytes(canonical_bytes(receipt))
            edge["transition_receipt_sha256"] = sha256_file(receipt_path)
            with self.assertRaisesRegex(
                ValidationError, "execution contracts drifted"
            ):
                _validate_earned_transition_receipts(
                    paths,
                    graph=graph,
                    checks={"C1": check},
                    kernel_composition_by_edge={},
                    required=False,
                )


if __name__ == "__main__":
    unittest.main()
