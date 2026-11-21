from __future__ import annotations

import hashlib
import json
import os
import sys
import tempfile
import unittest
from copy import deepcopy
from pathlib import Path
from unittest.mock import patch


REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "src"))

from proof_engine.errors import ValidationError
from proof_engine.local_policy import (
    LeanGraphLocalPolicy,
    load_lean_graph_local_policy,
    normalize_manifestless_gate_body,
    parse_lean_graph_local_policy,
    validated_local_contract_correction,
)
from proof_engine.personal_config import load_profile


def _policy_payload() -> dict[str, object]:
    return {
        "schema_version": 1,
        "contract_correction_rules": [
            {
                "rule_id": "recipe",
                "kind": "preapplied_recipe_reorder",
                "error_id": "ERR-RECIPE",
                "entity_id": "ENT-RECIPE",
                "finding_contains": ["recipe finding"],
                "required_contains": ["recipe correction"],
                "step_id": "STEP-RECIPE",
                "uses": ["component:SEM-ONE", "entity:ENT-SOURCE"],
            },
            {
                "rule_id": "scope",
                "kind": "preapplied_semantic_profile_scope",
                "error_id": "ERR-SCOPE",
                "entity_id": "ENT-SCOPE",
                "finding_contains": ["scope finding"],
                "required_contains": ["scope correction"],
                "component_ids": {
                    "normalization": "SEM-NORMALIZATION",
                    "object": "SEM-OBJECT",
                    "scope": "SEM-SCOPE",
                },
                "dependency_entity_ids": ["ENT-DEPENDENCY"],
                "step_id": "STEP-SCOPE",
                "output_component_ids": [
                    "SEM-OBJECT",
                    "SEM-SCOPE",
                    "SEM-NORMALIZATION",
                ],
                "binding_source_entity_id": "ENT-DEPENDENCY",
            },
            {
                "rule_id": "snapshot",
                "kind": "single_check_snapshot_change",
                "error_id": "ERR-SNAPSHOT",
                "entity_id": "ENT-SNAPSHOT",
                "finding_contains": ["snapshot finding"],
                "required_contains": ["snapshot correction"],
                "check_id": "CHECK-SNAPSHOT",
                "evidence_contains": ["compiler evidence"],
            },
            {
                "rule_id": "bootstrap",
                "kind": "empty_to_single_check_bootstrap",
                "error_id": "ERR-BOOTSTRAP",
                "entity_id": "ENT-BOOTSTRAP",
                "finding_contains": ["bootstrap finding"],
                "required_contains": ["bootstrap correction"],
                "check_id": "CHECK-BOOTSTRAP",
            },
        ],
        "manifestless_namespace_prefixes": [
            "Example.ProofEngineGates."
        ],
    }


def _common_error(rule: dict[str, object]) -> dict[str, object]:
    return {
        "error_id": rule["error_id"],
        "entity_id": rule["entity_id"],
        "kind": "review-discovered-contract-error",
        "prior_state": "open",
        "finding": " ".join(rule["finding_contains"]),
        "required_correction": " ".join(rule["required_contains"]),
    }


class LocalPolicyTest(unittest.TestCase):
    def test_generic_correction_resolver_integration_selfchecks(self) -> None:
        from proof_engine.lean_graph import (
            run_contract_correction_chain_self_check,
            run_contract_error_expansion_promotion_self_check,
        )
        run_contract_correction_chain_self_check()
        run_contract_error_expansion_promotion_self_check()

    def test_default_profile_loads_empty_policy(self) -> None:
        with patch.dict(os.environ, {"PROOF_ENGINE_CONFIG": ""}):
            self.assertEqual(
                load_lean_graph_local_policy(),
                LeanGraphLocalPolicy(),
            )

    def test_valid_relative_and_absolute_hash_pinned_references(self) -> None:
        payload = _policy_payload()
        policy_bytes = (
            json.dumps(payload, sort_keys=True) + "\n"
        ).encode("utf-8")
        digest = hashlib.sha256(policy_bytes).hexdigest()
        with tempfile.TemporaryDirectory() as raw:
            root = Path(raw)
            policy_path = root / "policy.private.json"
            profile_path = root / "profile.json"
            policy_path.write_bytes(policy_bytes)
            for configured_path in (
                policy_path.name,
                str(policy_path.resolve()),
            ):
                with self.subTest(configured_path=configured_path):
                    profile_path.write_text(
                        json.dumps(
                            {
                                "schema_version": 1,
                                "runtime": {
                                    "unrelated_setting": {"enabled": True},
                                    "lean_graph_private_policy": {
                                        "schema_version": 1,
                                        "path": configured_path,
                                        "sha256": digest,
                                    },
                                },
                            }
                        ),
                        encoding="utf-8",
                    )
                    with patch.dict(
                        os.environ,
                        {"PROOF_ENGINE_CONFIG": str(profile_path)},
                    ):
                        loaded = load_lean_graph_local_policy()
                    self.assertEqual(loaded.source_sha256, digest)
                    self.assertEqual(len(loaded.contract_correction_rules), 4)

    def test_configured_reference_failures_are_closed(self) -> None:
        payload = _policy_payload()
        valid_bytes = json.dumps(payload).encode("utf-8")
        duplicate_bytes = (
            b'{"schema_version":1,"schema_version":1,'
            b'"contract_correction_rules":[],'
            b'"manifestless_namespace_prefixes":[]}'
        )
        unknown_payload = {**payload, "unknown": True}
        cases = [
            ("missing", valid_bytes, "missing.private.json", "0" * 64, 1),
            ("bad hash", valid_bytes, "policy.private.json", "0" * 64, 1),
            (
                "unknown policy field",
                json.dumps(unknown_payload).encode("utf-8"),
                "policy.private.json",
                None,
                1,
            ),
            (
                "duplicate policy key",
                duplicate_bytes,
                "policy.private.json",
                None,
                1,
            ),
            (
                "boolean reference schema",
                valid_bytes,
                "policy.private.json",
                None,
                True,
            ),
        ]
        with tempfile.TemporaryDirectory() as raw:
            root = Path(raw)
            profile_path = root / "profile.json"
            policy_path = root / "policy.private.json"
            for label, data, configured_path, configured_hash, schema in cases:
                with self.subTest(label=label):
                    policy_path.write_bytes(data)
                    digest = configured_hash or hashlib.sha256(data).hexdigest()
                    profile_path.write_text(
                        json.dumps(
                            {
                                "schema_version": 1,
                                "runtime": {
                                    "lean_graph_private_policy": {
                                        "schema_version": schema,
                                        "path": configured_path,
                                        "sha256": digest,
                                    }
                                },
                            }
                        ),
                        encoding="utf-8",
                    )
                    with patch.dict(
                        os.environ,
                        {"PROOF_ENGINE_CONFIG": str(profile_path)},
                    ):
                        with self.assertRaises(ValidationError):
                            load_lean_graph_local_policy()

    def test_null_and_duplicate_profile_references_fail(self) -> None:
        profiles = [
            (
                '{"schema_version":1,"runtime":'
                '{"lean_graph_private_policy":null}}'
            ),
            (
                '{"schema_version":1,"runtime":{'
                '"lean_graph_private_policy":null,'
                '"lean_graph_private_policy":null}}'
            ),
        ]
        with tempfile.TemporaryDirectory() as raw:
            profile_path = Path(raw) / "profile.json"
            for profile in profiles:
                with self.subTest(profile=profile):
                    profile_path.write_text(profile, encoding="utf-8")
                    with patch.dict(
                        os.environ,
                        {"PROOF_ENGINE_CONFIG": str(profile_path)},
                    ):
                        with self.assertRaises(ValidationError):
                            load_profile()

    def test_all_four_rule_kinds_accept_only_the_exact_shape(self) -> None:
        policy = parse_lean_graph_local_policy(_policy_payload())
        rules = {
            rule["kind"]: rule
            for rule in policy.contract_correction_rules
        }

        recipe_rule = rules["preapplied_recipe_reorder"]
        recipe_manifest = {
            "entity_id": recipe_rule["entity_id"],
            "proof_contract": {
                "recipe": [
                    {
                        "id": recipe_rule["step_id"],
                        "uses": recipe_rule["uses"],
                        "bindings": [
                            {"source": recipe_rule["uses"][1]},
                            {"source": recipe_rule["uses"][0]},
                        ],
                    }
                ]
            },
        }
        recipe_error = {
            **_common_error(recipe_rule),
            "manifest_contract_sha256": "a" * 64,
            "semantic_component_snapshot": {"SEM": "b" * 64},
        }
        recipe_args = {
            "current_manifest": recipe_manifest,
            "current_manifest_contract_sha256": "a" * 64,
            "current_component_snapshot": {"SEM": "b" * 64},
            "current_formalization_check_snapshot": {},
        }
        self.assertTrue(
            validated_local_contract_correction(
                policy, recipe_error, **recipe_args
            )
        )
        invalid_recipe = deepcopy(recipe_manifest)
        invalid_recipe["proof_contract"]["recipe"][0]["uses"] = list(
            reversed(recipe_rule["uses"])
        )
        self.assertFalse(
            validated_local_contract_correction(
                policy,
                recipe_error,
                **{**recipe_args, "current_manifest": invalid_recipe},
            )
        )

        scope_rule = rules["preapplied_semantic_profile_scope"]
        scope_manifest = {
            "entity_id": scope_rule["entity_id"],
            "dependencies": [
                {"entity_id": scope_rule["dependency_entity_ids"][0]}
            ],
            "mathematical_definition": {
                "semantic_profile": {
                    "component_ids": scope_rule["component_ids"]
                }
            },
            "proof_contract": {
                "recipe": [
                    {
                        "id": scope_rule["step_id"],
                        "output_component_ids": scope_rule[
                            "output_component_ids"
                        ],
                        "bindings": [
                            {
                                "source": (
                                    "entity:"
                                    + scope_rule[
                                        "binding_source_entity_id"
                                    ]
                                )
                            }
                        ],
                    }
                ]
            },
        }
        scope_error = {
            **_common_error(scope_rule),
            "manifest_contract_sha256": "c" * 64,
            "semantic_component_snapshot": {"SEM": "d" * 64},
        }
        scope_args = {
            "current_manifest": scope_manifest,
            "current_manifest_contract_sha256": "c" * 64,
            "current_component_snapshot": {"SEM": "d" * 64},
            "current_formalization_check_snapshot": {},
        }
        self.assertTrue(
            validated_local_contract_correction(
                policy, scope_error, **scope_args
            )
        )
        invalid_scope = deepcopy(scope_manifest)
        invalid_scope["dependencies"] = [{"entity_id": "ENT-OTHER"}]
        self.assertFalse(
            validated_local_contract_correction(
                policy,
                scope_error,
                **{**scope_args, "current_manifest": invalid_scope},
            )
        )

        snapshot_rule = rules["single_check_snapshot_change"]
        snapshot_error = {
            **_common_error(snapshot_rule),
            "formalization_check_snapshot": {
                snapshot_rule["check_id"]: "e" * 64
            },
            "evidence": snapshot_rule["evidence_contains"],
        }
        snapshot_current = {snapshot_rule["check_id"]: "f" * 64}
        self.assertTrue(
            validated_local_contract_correction(
                policy,
                snapshot_error,
                current_manifest={},
                current_manifest_contract_sha256="",
                current_component_snapshot={},
                current_formalization_check_snapshot=snapshot_current,
            )
        )
        self.assertFalse(
            validated_local_contract_correction(
                policy,
                snapshot_error,
                current_manifest={},
                current_manifest_contract_sha256="",
                current_component_snapshot={},
                current_formalization_check_snapshot=(
                    snapshot_error["formalization_check_snapshot"]
                ),
            )
        )

        bootstrap_rule = rules["empty_to_single_check_bootstrap"]
        bootstrap_error = {
            **_common_error(bootstrap_rule),
            "formalization_check_snapshot": {},
            "manifest": "Example/Gate/gate.json",
            "evidence": ["Example/Gate/Entry.lean"],
        }
        bootstrap_current = {bootstrap_rule["check_id"]: "1" * 64}
        self.assertTrue(
            validated_local_contract_correction(
                policy,
                bootstrap_error,
                current_manifest={},
                current_manifest_contract_sha256="",
                current_component_snapshot={},
                current_formalization_check_snapshot=bootstrap_current,
            )
        )
        self.assertFalse(
            validated_local_contract_correction(
                policy,
                {**bootstrap_error, "evidence": ["Other/Entry.lean"]},
                current_manifest={},
                current_manifest_contract_sha256="",
                current_component_snapshot={},
                current_formalization_check_snapshot=bootstrap_current,
            )
        )

    def test_multiple_matching_rules_raise(self) -> None:
        payload = _policy_payload()
        recipe = deepcopy(payload["contract_correction_rules"][0])
        scope = deepcopy(payload["contract_correction_rules"][1])
        scope.update(
            {
                "error_id": recipe["error_id"],
                "entity_id": recipe["entity_id"],
                "finding_contains": recipe["finding_contains"],
                "required_contains": recipe["required_contains"],
                "dependency_entity_ids": ["ENT-SOURCE"],
                "step_id": recipe["step_id"],
                "binding_source_entity_id": "ENT-SOURCE",
            }
        )
        payload["contract_correction_rules"] = [recipe, scope]
        manifest = {
            "entity_id": recipe["entity_id"],
            "dependencies": [
                {"entity_id": scope["dependency_entity_ids"][0]}
            ],
            "mathematical_definition": {
                "semantic_profile": {
                    "component_ids": scope["component_ids"]
                }
            },
            "proof_contract": {
                "recipe": [
                    {
                        "id": recipe["step_id"],
                        "uses": recipe["uses"],
                        "output_component_ids": scope[
                            "output_component_ids"
                        ],
                        "bindings": [
                            {"source": recipe["uses"][1]},
                            {"source": recipe["uses"][0]},
                        ],
                    }
                ]
            },
        }
        policy = parse_lean_graph_local_policy(payload)
        error = {
            **_common_error(recipe),
            "manifest_contract_sha256": "a" * 64,
            "semantic_component_snapshot": {},
        }
        with self.assertRaisesRegex(ValidationError, "multiple rules"):
            validated_local_contract_correction(
                policy,
                error,
                current_manifest=manifest,
                current_manifest_contract_sha256="a" * 64,
                current_component_snapshot={},
                current_formalization_check_snapshot={},
            )

    def test_namespace_normalization_is_empty_by_default_and_exact(self) -> None:
        value = (
            "Example.ProofEngineGates.Target ∧ "
            "Other.ProofEngineGates.Target"
        )
        self.assertEqual(
            normalize_manifestless_gate_body(
                LeanGraphLocalPolicy(),
                value,
            ),
            value,
        )
        policy = parse_lean_graph_local_policy(
            {
                "schema_version": 1,
                "contract_correction_rules": [],
                "manifestless_namespace_prefixes": [
                    "Example.ProofEngineGates.",
                    "Other.ProofEngineGates.",
                ],
            }
        )
        self.assertEqual(
            normalize_manifestless_gate_body(policy, value),
            "Target ∧ Target",
        )


if __name__ == "__main__":
    unittest.main()
