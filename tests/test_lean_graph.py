from __future__ import annotations

import json
import re
import subprocess
import sys
import tempfile
import unittest
from contextlib import contextmanager
from pathlib import Path
from unittest.mock import patch

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "src"))

from proof_engine.installer import install_project
from proof_engine.gates import run_registered_check
from proof_engine.cli import (
    _context_owner_excluded_entity_ids,
    _merge_component_roles,
    _validate_attestation_in_current_scope,
    main,
)
from proof_engine.compiler_hook import guard_command
from proof_engine.errors import ValidationError
from proof_engine.io import (
    atomic_write,
    canonical_bytes,
    load_json_stable,
    sha256_bytes,
    sha256_file,
)
from proof_engine.lean_graph import (
    Declaration,
    LEAN_PARSE_CACHE_SCHEMA_VERSION,
    backfill_kernel_git_milestone,
    audit_lean_semantic_duplicates,
    _declaration_local_identifiers,
    _declarations,
    _entity_owned_lean_sources,
    _gate_forall_equality_parts,
    _claim_scope_contract,
    _load_config,
    _manifest_semantic_fingerprint,
    _is_lake_configuration_source,
    _resolve_dependencies,
    _semantic_profile_component_ids,
    _self_produced_output_is_declared,
    claim_lean_entity,
    complete_lean_entity_decomposition,
    complete_lean_parent_wiring,
    entity_build_target,
    flag_lean_contract_error,
    freeze_lean_plan,
    heartbeat_lean_entity_claim,
    inspect_lean_claim_drift,
    lean_work_frontier,
    lean_work_coverage,
    lean_owner_continuation_frontier,
    list_lean_contract_errors,
    milestone_lean_entity_claim,
    initialize_lean_graph,
    promote_lean_entity_kernel_only,
    propose_lean_proof_closure,
    record_lean_entity_preflight,
    retire_lean_semantic_duplicate,
    release_lean_entity_claim,
    resolve_lean_contract_error,
    require_lean_entity_claim,
    scan_lean_graph,
    upgrade_legacy_lean_plan_for_claims,
)
from proof_engine.lean_entities import (
    _declaration_parameter_prefix,
    _component_producer_dependencies,
    _interface_component_dependency_entities,
    _is_declared_producer_child_gate_dependency,
    _is_current_sealed_kernel_dependency,
    _local_semantic_dependency_cone,
    _proof_dependency_frontier,
    _recipe_foundation_declarations,
    _sealed_child_gate_implementation_cone,
    build_atomicity_attestation,
    validate_atomicity_attestation,
    _is_parser_generated_structure_projection,
    render_entity_workcards,
)
from proof_engine.lean_artifacts import (
    lean_module_artifact_paths,
    prepare_importable_lean_artifact,
    validate_importable_lean_artifact,
)
from proof_engine.paths import ProjectPaths


def write(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")


def write_entity_manifest(path: Path, manifest: dict[str, object]) -> None:
    if manifest.get("gate_kind") == "expansion":
        manifest.pop("adversarial_atomicity_attestation", None)
    else:
        manifest["adversarial_atomicity_attestation"] = build_atomicity_attestation(
            manifest,
            reviewer="fresh-agent-test-reviewer",
            reviewed_at_utc="2026-08-08T00:00:00Z",
            fresh_agent_simulation=(
                "A fresh worker followed every typed recipe input and exact component identifier "
                "without repository search, paper rereading, or inventing an additional subgoal."
            ),
            failure_probe=(
                "The review deliberately removed each basis binding and changed the target scope; "
                "both mutations exposed an unavailable input or semantic-component closure failure."
            ),
            black_box_audit=(
                "Every noun in the target was matched to a canonical semantic component and every "
                "proof action was matched to one pinned declaration or a declared dependency."
            ),
        )
    path.write_bytes(canonical_bytes(manifest))


class LeanGraphTest(unittest.TestCase):
    def test_semantic_fingerprint_ignores_component_set_presentation_order(self) -> None:
        first = {
            "mathematical_definition": {
                "statement": "Exact target.",
                "variables": "x",
                "semantic_profile": {
                    "object": "object",
                    "scope": "scope",
                    "normalization": "normalization",
                    "component_ids": {
                        "scope": ["SEM-B", "SEM-A", "SEM-A"],
                        "object": ["SEM-X"],
                    },
                },
            }
        }
        second = {
            "mathematical_definition": {
                **first["mathematical_definition"],
                "semantic_profile": {
                    **first["mathematical_definition"]["semantic_profile"],
                    "component_ids": {
                        "object": ["SEM-X"],
                        "scope": ["SEM-A", "SEM-B"],
                    },
                },
            }
        }
        self.assertEqual(
            _manifest_semantic_fingerprint(first),
            _manifest_semantic_fingerprint(second),
        )

    def setUp(self) -> None:
        self.temp = tempfile.TemporaryDirectory(prefix="proof-engine-lean-graph-")
        self.root = Path(self.temp.name)
        install_project(self.root, project_id="lean-graph-project")
        subprocess.run(["git", "init", "-q"], cwd=self.root, check=True)
        subprocess.run(["git", "config", "user.email", "test@example.invalid"], cwd=self.root, check=True)
        subprocess.run(["git", "config", "user.name", "Proof Engine Test"], cwd=self.root, check=True)
        subprocess.run(["git", "config", "core.autocrlf", "false"], cwd=self.root, check=True)
        write(
            self.root / "lean" / "Demo" / "A.lean",
            "namespace Demo\ndef helper : Prop := True\nend Demo\n",
        )
        write(
            self.root / "lean" / "Demo" / "Main.lean",
            "import Demo.A\nnamespace Demo\ntheorem main : helper := by trivial\nend Demo\n",
        )
        write(
            self.root / "lean" / "Demo" / "Orphan.lean",
            "namespace Demo\ndef oldOrphan : Prop := True\nend Demo\n",
        )
        subprocess.run(["git", "add", "."], cwd=self.root, check=True)
        subprocess.run(["git", "commit", "-qm", "fixture"], cwd=self.root, check=True)
        self.paths = ProjectPaths.discover(self.root)
        self.initial = initialize_lean_graph(
            self.paths,
            lean_root="lean",
            git_root=".",
            include_globs=["Demo/**/*.lean"],
            root_modules=["Demo.Main"],
            gate_name_regex=r"(?:Gate|Input|Output)$",
            install_hook=True,
        )

    def tearDown(self) -> None:
        self.temp.cleanup()

    def test_graph_records_real_declaration_consumer_and_baseline_orphan(self) -> None:
        modules = {item["module"]: item for item in self.initial.payload["modules"]}
        self.assertTrue(modules["Demo.A"]["root_reachable"])
        self.assertEqual(modules["Demo.A"]["declaration_consumers"], ["Demo.Main"])
        self.assertEqual(
            self.initial.payload["orphan_modules"],
            [
                {
                    "module": "Demo.Orphan",
                    "path": "lean/Demo/Orphan.lean",
                    "state": "baseline",
                }
            ],
        )
        self.assertEqual(
            subprocess.run(
                ["git", "config", "--get", "core.hooksPath"],
                cwd=self.root,
                stdin=subprocess.DEVNULL,
                capture_output=True,
                text=True,
                check=True,
            ).stdout.strip(),
            ".githooks",
        )

    def test_receiver_projection_uses_written_local_structure_type(self) -> None:
        def declaration(
            name: str,
            *,
            text: str,
            tokens: tuple[str, ...] = (),
            locals_: tuple[str, ...] = (),
        ) -> Declaration:
            return Declaration(
                name=name,
                short_name=name.rsplit(".", 1)[-1],
                kind="def",
                module="Demo.TypedProjection",
                path="lean/Demo/TypedProjection.lean",
                line=1,
                end_line=1,
                text=text,
                is_gate=False,
                obligation_count=0,
                identifier_tokens=tokens,
                local_identifiers=locals_,
                expansion_candidates=(),
            )

        declarations = [
            declaration(name="Demo.First", text="structure First where"),
            declaration(name="Demo.First.period", text="def First.period := 1"),
            declaration(name="Demo.Second.period", text="def Second.period := 2"),
            declaration(
                name="Demo.useFirst",
                text="def useFirst (data : First) : Nat := data.period",
                tokens=("First", "Nat", "data.period"),
                locals_=("data",),
            ),
        ]

        direct, _ = _resolve_dependencies(declarations, {})

        self.assertIn("Demo.First.period", direct["Demo.useFirst"])
        self.assertNotIn("Demo.Second.period", direct["Demo.useFirst"])

    def test_nested_local_projection_does_not_guess_global_tail(self) -> None:
        def declaration(
            name: str,
            *,
            text: str,
            tokens: tuple[str, ...] = (),
            locals_: tuple[str, ...] = (),
        ) -> Declaration:
            return Declaration(
                name=name,
                short_name=name.rsplit(".", 1)[-1],
                kind="def",
                module="Demo.NestedProjection",
                path="lean/Demo/NestedProjection.lean",
                line=1,
                end_line=1,
                text=text,
                is_gate=False,
                obligation_count=0,
                identifier_tokens=tokens,
                local_identifiers=locals_,
                expansion_candidates=(),
            )

        declarations = [
            declaration(
                name="Unrelated.leftSourcePrimes",
                text="def Unrelated.leftSourcePrimes := 1",
            ),
            declaration(
                name="Demo.useNested",
                text="def useNested (block : Sigma fun _ => Nat) := "
                "block.1.crt.leftSourcePrimes",
                tokens=("Sigma", "Nat", "block.1.crt.leftSourcePrimes"),
                locals_=("block",),
            ),
        ]

        direct, _ = _resolve_dependencies(declarations, {})

        self.assertNotIn(
            "Unrelated.leftSourcePrimes", direct["Demo.useNested"]
        )

    def test_opened_namespace_candidate_precedes_ambiguous_global_short_name(self) -> None:
        def declaration(name: str, module: str, *, tokens: tuple[str, ...] = ()) -> Declaration:
            return Declaration(
                name=name,
                short_name=name.rsplit(".", 1)[-1],
                kind="def",
                module=module,
                path=f"lean/{module.replace('.', '/')}.lean",
                line=1,
                end_line=1,
                text=f"def {name.rsplit('.', 1)[-1]} := True",
                is_gate=False,
                obligation_count=0,
                identifier_tokens=tokens,
                local_identifiers=(),
                expansion_candidates=(),
            )

        declarations = [
            declaration("Demo.Occupied.ownerBundle", "Demo.Occupied"),
            declaration("Demo.Weighted.ownerBundle", "Demo.Weighted"),
            declaration("Demo.Use.result", "Demo.Use", tokens=("ownerBundle",)),
        ]

        direct, _ = _resolve_dependencies(
            declarations, {"Demo.Use": ("Demo.Occupied",)}
        )

        self.assertEqual(direct["Demo.Use.result"], {"Demo.Occupied.ownerBundle"})

    def test_nested_namespaces_and_sections_qualify_each_declaration(self) -> None:
        declarations = _declarations(
            "Demo.Nested",
            "lean/Demo/Nested.lean",
            """namespace Outer
def first : Prop := True
namespace Inner
section Local
def nested : Prop := True
end Local
end Inner
def after : Prop := True
end Outer
""",
            re.compile(r"(?:Gate|Input|Output)$"),
        )
        self.assertEqual(
            [declaration.name for declaration in declarations],
            ["Outer.first", "Outer.Inner.nested", "Outer.after"],
        )

    def test_unconnected_build_target_is_rejected_before_compiler(self) -> None:
        path = self.root / "lean" / "Demo" / "New.lean"
        write(path, "namespace Demo\ndef newHelper : Prop := True\nend Demo\n")
        report = scan_lean_graph(
            self.paths, focus_paths={"lean/Demo/New.lean"}
        )
        self.assertTrue(any("not reachable" in error for error in report.errors))

    def test_import_only_connection_is_rejected(self) -> None:
        path = self.root / "lean" / "Demo" / "New.lean"
        write(path, "namespace Demo\ndef newHelper : Prop := True\nend Demo\n")
        write(
            self.root / "lean" / "Demo" / "Main.lean",
            "import Demo.A\nimport Demo.New\nnamespace Demo\n"
            "theorem main : helper := by trivial\nend Demo\n",
        )
        report = scan_lean_graph(
            self.paths, focus_paths={"lean/Demo/New.lean"}
        )
        self.assertTrue(any("no declaration is consumed" in error for error in report.errors))

    def test_consumed_module_passes_and_duplicate_expansion_is_blocked(self) -> None:
        path = self.root / "lean" / "Demo" / "New.lean"
        write(path, "namespace Demo\ndef newHelper : Prop := True\nend Demo\n")
        write(
            self.root / "lean" / "Demo" / "Main.lean",
            "import Demo.A\nimport Demo.New\nnamespace Demo\n"
            "theorem main : helper ∧ newHelper := by exact ⟨trivial, trivial⟩\nend Demo\n",
        )
        report = scan_lean_graph(self.paths)
        self.assertFalse(report.errors)

        write(
            path,
            "namespace Demo\ndef expanded : Prop := True\n"
            "theorem newHelper : expanded := by\n"
            "  unfold expanded\n  unfold expanded\n  trivial\nend Demo\n",
        )
        report = scan_lean_graph(
            self.paths, focus_paths={"lean/Demo/New.lean"}
        )
        self.assertTrue(any("expanded 2 times" in error for error in report.errors))

    def test_repeated_local_hypothesis_rewrites_are_not_definition_expansions(self) -> None:
        path = self.root / "lean" / "Demo" / "New.lean"
        write(
            path,
            "namespace Demo\ntheorem newHelper (h : True) : True := by\n"
            "  simp [h]\n  simp [h]\nend Demo\n",
        )
        write(
            self.root / "lean" / "Demo" / "Main.lean",
            "import Demo.A\nimport Demo.New\nnamespace Demo\n"
            "theorem main : helper := by trivial\nend Demo\n",
        )
        report = scan_lean_graph(
            self.paths,
            focus_paths={"lean/Demo/New.lean"},
        )
        self.assertFalse(
            any("optimization violation" in error for error in report.errors)
        )

    def test_raw_compiler_attempt_is_blocked_before_subprocess(self) -> None:
        result = guard_command(
            "lean",
            ["-c", "raise SystemExit(99)"],
            actual=sys.executable,
            cwd=self.root,
            environment={},
        )
        self.assertEqual(result, 86)

    def test_unchanged_sources_are_loaded_from_parse_cache(self) -> None:
        with patch(
            "proof_engine.lean_graph._read_source",
            side_effect=AssertionError("unchanged source was reparsed"),
        ):
            report = scan_lean_graph(self.paths)
        self.assertFalse(report.errors)

    def test_malformed_parse_cache_is_rebuilt_instead_of_blocking_scan(self) -> None:
        cache_path = self.root / ".proof-engine" / "cache" / "lean-parse-v2.json"
        write(cache_path, '{"schema_version": 4}\n*** partial concurrent write')

        report = scan_lean_graph(self.paths)

        self.assertFalse(report.errors)
        rebuilt = json.loads(cache_path.read_text(encoding="utf-8"))
        self.assertEqual(
            rebuilt["schema_version"], LEAN_PARSE_CACHE_SCHEMA_VERSION
        )
        self.assertTrue(rebuilt["sources"])

    def test_atomic_write_retries_transient_windows_permission_race(self) -> None:
        target = self.root / "transient.txt"
        real_replace = __import__("os").replace
        attempts = 0

        def flaky_replace(source: str | Path, destination: str | Path) -> None:
            nonlocal attempts
            attempts += 1
            if attempts == 1:
                raise PermissionError("transient reader lock")
            real_replace(source, destination)

        with patch("proof_engine.io.os.replace", side_effect=flaky_replace):
            atomic_write(target, b"stable\n")
        self.assertEqual(attempts, 2)
        self.assertEqual(target.read_bytes(), b"stable\n")

    def test_stable_json_read_retries_a_concurrent_generation_change(self) -> None:
        target = self.root / "registry.json"
        with patch.object(
            Path,
            "read_bytes",
            side_effect=[
                b'{"generation": 1}',
                b'{"generation": 2}',
                b'{"generation": 2}',
                b'{"generation": 2}',
            ],
        ):
            self.assertEqual(
                load_json_stable(target, attempts=2, delay_seconds=0),
                {"generation": 2},
            )

    def test_stable_json_read_retries_transient_windows_permission_race(self) -> None:
        target = self.root / "registry.json"
        with patch.object(
            Path,
            "read_bytes",
            side_effect=[
                PermissionError("transient writer lock"),
                b'{"generation": 3}',
                b'{"generation": 3}',
            ],
        ):
            self.assertEqual(
                load_json_stable(target, attempts=2, delay_seconds=0),
                {"generation": 3},
            )


class NestedLeanGitRootTest(unittest.TestCase):
    def test_nested_git_paths_and_hook_are_project_relative(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-nested-lean-") as raw:
            root = Path(raw)
            install_project(root, project_id="nested-lean-project")
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            nested = root / "formalization"
            nested.mkdir()
            subprocess.run(["git", "init", "-q"], cwd=nested, check=True)
            for repository in (root, nested):
                subprocess.run(
                    ["git", "config", "user.email", "test@example.invalid"],
                    cwd=repository,
                    check=True,
                )
                subprocess.run(
                    ["git", "config", "user.name", "Proof Engine Test"],
                    cwd=repository,
                    check=True,
                )
                subprocess.run(
                    ["git", "config", "core.autocrlf", "false"],
                    cwd=repository,
                    check=True,
                )
            write(
                nested / "Demo" / "Main.lean",
                "namespace Demo\ntheorem main : True := by trivial\nend Demo\n",
            )
            subprocess.run(["git", "add", "."], cwd=nested, check=True)
            subprocess.run(["git", "commit", "-qm", "lean fixture"], cwd=nested, check=True)
            write(
                nested / "Demo" / "Main.lean",
                "namespace Demo\ndef expanded : Prop := True\n"
                "theorem main : expanded := by\n"
                "  unfold expanded\n  unfold expanded\n  trivial\nend Demo\n",
            )
            subprocess.run(["git", "add", ".proof-engine"], cwd=root, check=True)
            subprocess.run(["git", "commit", "-qm", "engine fixture"], cwd=root, check=True)
            paths = ProjectPaths.discover(root)
            report = initialize_lean_graph(
                paths,
                lean_root="formalization",
                git_root="formalization",
                include_globs=["Demo/**/*.lean"],
                root_modules=["Demo.Main"],
                gate_name_regex=r"(?:Gate|Input|Output)$",
                install_hook=True,
            )
            module = report.payload["modules"][0]
            self.assertEqual(module["path"], "formalization/Demo/Main.lean")
            self.assertTrue(module["tracked"])
            self.assertFalse(report.errors)
            with (nested / "Demo" / "Main.lean").open("a", encoding="utf-8") as stream:
                stream.write("\n")
            changed = scan_lean_graph(paths)
            self.assertTrue(any("expanded 2 times" in row for row in changed.errors))
            self.assertEqual(
                subprocess.run(
                    ["git", "config", "--get", "core.hooksPath"],
                    cwd=nested,
                    stdin=subprocess.DEVNULL,
                    capture_output=True,
                    text=True,
                    check=True,
                ).stdout.strip(),
                ".githooks",
            )
            hook_text = (nested / ".githooks" / "pre-commit").read_text(encoding="utf-8")
            self.assertIn('git_root="$(git rev-parse --show-toplevel)"', hook_text)
            self.assertIn('project_root="$(cd "$git_root/.." && pwd -P)"', hook_text)
            self.assertIn(
                "ProofEngineGates changes must be committed by lean work milestone",
                hook_text,
            )
            self.assertNotIn(root.as_posix(), hook_text)


class DeclarationHeaderTest(unittest.TestCase):
    def test_parameter_prefix_ignores_doc_comments_and_modifiers(self) -> None:
        source = (
            "namespace Demo\n"
            "/-- Fake text `def GuardedGate : False` must stay inert. -/\n"
            "noncomputable def GuardedGate (X : Nat) : Prop := X = X\n"
            "end Demo\n"
        )
        declarations = _declarations(
            "Demo.Entry",
            "Demo/Entry.lean",
            source,
            re.compile(r"Gate$"),
        )
        gate = next(item for item in declarations if item.short_name == "GuardedGate")
        self.assertEqual(_declaration_parameter_prefix(gate), "(X : Nat)")

    def test_lake_configuration_sources_are_not_proof_modules(self) -> None:
        self.assertTrue(_is_lake_configuration_source(Path("lakefile.lean")))
        self.assertTrue(_is_lake_configuration_source(Path("lakefile.bridge.lean")))
        self.assertFalse(_is_lake_configuration_source(Path("LakefileLemma.lean")))

    def test_external_lake_build_root_requires_exact_allowlist(self) -> None:
        with tempfile.TemporaryDirectory(prefix="proof-engine-artifact-project-") as raw:
            with tempfile.TemporaryDirectory(prefix="proof-engine-artifact-cache-") as cache:
                root = Path(raw)
                lean_root = root / "lean"
                lean_root.mkdir()
                external_root = Path(cache).resolve()
                build_dir = external_root / "build"
                build_dir.mkdir()
                write(
                    lean_root / "lakefile.lean",
                    "import Lake\npackage Demo where\n"
                    f'  buildDir := "{build_dir.as_posix()}"\n',
                )
                write(lean_root / "Demo" / "Entry.lean", "def demo : True := True.intro\n")
                with self.assertRaisesRegex(
                    ValidationError, "every explicitly allowed external"
                ):
                    lean_module_artifact_paths(lean_root, "Demo.Entry")

                paths = lean_module_artifact_paths(
                    lean_root,
                    "Demo.Entry",
                    allowed_lake_build_roots=(external_root,),
                )
                assert paths is not None
                olean, ilean = paths
                write(olean, "olean\n")
                write(ilean, "ilean\n")
                payload = {
                    "importable_artifact": {
                        "schema_version": 1,
                        "module": "Demo.Entry",
                        "entry_source_path": "lean/Demo/Entry.lean",
                        "entry_source_sha256": sha256_file(lean_root / "Demo" / "Entry.lean"),
                        "olean_path": "external:" + olean.resolve().as_posix(),
                        "olean_sha256": sha256_file(olean),
                        "ilean_path": "external:" + ilean.resolve().as_posix(),
                        "ilean_sha256": sha256_file(ilean),
                    }
                }
                validate_importable_lean_artifact(
                    project_root=root,
                    lean_root=lean_root,
                    entry_module="Demo.Entry",
                    receipt_payload=payload,
                    allowed_lake_build_roots=(external_root,),
                )


class LeanSemanticEntityTest(unittest.TestCase):
    def setUp(self) -> None:
        self.coverage_refresh_patcher = patch(
            "proof_engine.cli._schedule_lean_coverage_background_refresh",
            return_value=False,
        )
        self.coverage_refresh_patcher.start()
        self.temp = tempfile.TemporaryDirectory(prefix="proof-engine-lean-entity-")
        self.root = Path(self.temp.name)
        install_project(self.root, project_id="lean-entity-project")
        subprocess.run(["git", "init", "-q"], cwd=self.root, check=True)
        subprocess.run(["git", "config", "user.email", "test@example.invalid"], cwd=self.root, check=True)
        subprocess.run(["git", "config", "user.name", "Proof Engine Test"], cwd=self.root, check=True)
        subprocess.run(["git", "config", "core.autocrlf", "false"], cwd=self.root, check=True)
        write(self.root / "paper.md", "# Paper\n\nExact sample gate.\n")
        write(
            self.root / "lean" / "Demo" / "A.lean",
            "namespace Demo\ndef helper : Prop := True\nend Demo\n",
        )
        write(
            self.root / "lean" / "ProofEngineGates" / "sample" / "Entry.lean",
            "import Demo.A\nnamespace Demo\ndef SampleGate : Prop := helper\n"
            "theorem closeSampleProof : SampleGate := by trivial\nend Demo\n",
        )
        write(
            self.root / "lean" / "Demo" / "Main.lean",
            "import Demo.A\nimport ProofEngineGates.sample.Entry\n"
            "namespace Demo\ntheorem main (_h : SampleGate) : helper := by trivial\nend Demo\n",
        )
        reference = {
            "id": "REF-SAMPLE",
            "kind": "paper",
            "path": "paper.md",
            "sha256": sha256_file(self.root / "paper.md"),
            "locator": "Exact sample gate",
            "declared_taint": [],
            "anchors": [],
        }
        (self.root / ".proof-engine" / "data" / "references.json").write_bytes(
            canonical_bytes({"schema_version": 1, "references": [reference]})
        )
        manifest = {
            "schema_version": 3,
            "entity_id": "ENT-SAMPLE",
            "canonical_name": "sample exact gate",
            "gate_kind": "atomic",
            "semantic_reference_id": "REF-SAMPLE",
            "mathematical_definition": {
                "statement": "The sample proposition is true.",
                "variables": "none",
                "semantic_profile": {
                    "object": "sample proposition",
                    "scope": "exact",
                    "normalization": "canonical",
                    "component_ids": {
                        "object": "SEM-DEMO-HELPER",
                        "scope": "SEM-DEMO-HELPER",
                        "normalization": "SEM-DEMO-HELPER",
                    },
                },
            },
            "lean_contract": {
                "entry_module": "ProofEngineGates.sample.Entry",
                "gate_declaration": "Demo.SampleGate",
                "close_declaration": "Demo.closeSampleProof",
            },
            "dependencies": [],
            "assembly_basis": [
                {
                    "declaration": "Demo.helper",
                    "role": "the exact proposition unfolded by the sample gate",
                    "check_id": None,
                    "declaration_sha256": sha256_bytes(
                        "def helper : Prop := True\nend Demo\n".encode("utf-8")
                    ),
                    "component_ids": ["SEM-DEMO-HELPER"],
                }
            ],
            "proof_contract": {
                "paper_route": "paper.md: Exact sample gate",
                "acceptance": "Prove Demo.SampleGate from Demo.helper.",
                "decomposition_complete": True,
                "max_local_declarations": 4,
                "max_source_lines": 40,
                "recipe": [
                    {
                        "id": "STEP-1",
                        "operation": "unfold the exact sample gate definition",
                        "operation_kind": "definition",
                        "uses": ["basis:Demo.helper"],
                        "bindings": [
                            {
                                "source": "basis:Demo.helper",
                                "role": "the proposition definition used by SampleGate",
                                "instantiation": "use Demo.helper without parameters",
                            }
                        ],
                        "transformation": "replace Demo.SampleGate by its definition Demo.helper",
                        "output": "a proof term inhabiting the exact sample gate",
                        "output_type": "Demo.SampleGate",
                        "output_component_ids": ["SEM-DEMO-HELPER"],
                        "semantic_transports": [],
                        "side_conditions": [],
                        "reference_id": "REF-SAMPLE",
                        "produces": "Demo.closeSampleProof",
                    }
                ],
            },
            "build": {
                "cwd": ".",
                "command": [sys.executable, "-c", "raise SystemExit(0)"],
                "timeout_seconds": 30,
            },
        }
        manifest_path = (
            self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        )
        write_entity_manifest(manifest_path, manifest)
        subprocess.run(["git", "add", "."], cwd=self.root, check=True)
        subprocess.run(["git", "commit", "-qm", "fixture"], cwd=self.root, check=True)
        self.paths = ProjectPaths.discover(self.root)
        initialize_lean_graph(
            self.paths,
            lean_root="lean",
            git_root=".",
            include_globs=["Demo/**/*.lean", "ProofEngineGates/**/*.lean"],
            root_modules=["Demo.Main"],
            gate_name_regex=r"(?:Gate|Input|Output)$",
            install_hook=False,
        )
        (self.root / ".proof-engine" / "data" / "lean-semantic-components.json").write_bytes(
            canonical_bytes(
                {
                    "schema_version": 1,
                    "components": [
                        {
                            "id": "SEM-DEMO-HELPER",
                            "evidence_kind": "lean-definition",
                            "declaration": "Demo.helper",
                            "declaration_sha256": sha256_bytes(
                                "def helper : Prop := True\nend Demo\n".encode("utf-8")
                            ),
                            "definition": "The exact canonical sample proposition Demo.helper.",
                            "roles": ["normalization", "object", "scope"],
                        }
                    ],
                }
            )
        )

    def _write_synthetic_formalization_check(
        self,
        *,
        check_id: str,
        entry_path: Path,
        stdout_marker: str,
    ) -> dict[str, Path]:
        """Register a bounded synthetic backend that emits the artifact protocol."""

        write(
            self.root / "lean" / "lakefile.toml",
            'name = "SyntheticArtifactFixture"\nbuildDir = "b"\n',
        )
        source_olean = entry_path.with_suffix(".olean")
        source_ilean = entry_path.with_suffix(".ilean")
        artifact_script = (
            "import os; from pathlib import Path; "
            "assert os.environ.get('PROOF_ENGINE_ENTITY_BUILD') == '1'; "
            "memory_cap = '-M16384'; "
            "assert memory_cap == '-M16384'; "
            f"Path({str(source_olean)!r}).write_bytes(b'synthetic-olean'); "
            f"Path({str(source_ilean)!r}).write_bytes(b'synthetic-ilean'); "
            f"print({stdout_marker!r})"
        )
        check = {
            "id": check_id,
            "kind": "formalization",
            "command": [sys.executable, "-c", artifact_script],
            "cwd": ".",
            "timeout_seconds": 30,
            "required_exit_code": 0,
            "required_stdout_regex": re.escape(stdout_marker),
            "memory_mib": 16384,
            "assumptions": [],
            "inputs": [
                {
                    "path": entry_path.relative_to(self.root).as_posix(),
                    "sha256": sha256_file(entry_path),
                    "forbidden_tokens": ["sorry", "admit", "axiom"],
                }
            ],
        }
        self.paths.checks.write_bytes(
            canonical_bytes({"schema_version": 1, "checks": [check]})
        )
        module = (
            entry_path.relative_to(self.root / "lean")
            .with_suffix("")
            .as_posix()
            .replace("/", ".")
        )
        canonical = lean_module_artifact_paths(self.root / "lean", module)
        assert canonical is not None
        return {
            "source_olean": source_olean,
            "source_ilean": source_ilean,
            "canonical_olean": canonical[0],
            "canonical_ilean": canonical[1],
        }

    def test_focused_scan_skips_only_unrelated_source_deleted_during_scan(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        target = self.root / "lean" / "ProofEngineGates" / "sample" / "Entry.lean"
        ambient = (
            self.root
            / "lean"
            / "ProofEngineGates"
            / "ambient-in-progress"
            / "Entry.lean"
        )
        write(ambient, "namespace Ambient\ndef transient : Prop := True\nend Ambient\n")
        target_relative = target.relative_to(self.root).as_posix()
        original_sha256_file = sha256_file

        def delete_ambient_before_hash(path: Path) -> str:
            if path.resolve() == ambient.resolve():
                ambient.unlink()
            return original_sha256_file(path)

        with patch(
            "proof_engine.lean_graph.sha256_file",
            side_effect=delete_ambient_before_hash,
        ):
            report = scan_lean_graph(
                self.paths,
                focus_paths={target_relative},
                focus_entity_id="ENT-SAMPLE",
            )
        self.assertTrue(
            any("disappeared during concurrent work" in warning for warning in report.warnings),
            report.warnings,
        )

        write(ambient, "namespace Ambient\ndef transient : Prop := True\nend Ambient\n")

        def delete_target_before_hash(path: Path) -> str:
            if path.resolve() == target.resolve():
                target.unlink()
            return original_sha256_file(path)

        with patch(
            "proof_engine.lean_graph.sha256_file",
            side_effect=delete_target_before_hash,
        ), self.assertRaisesRegex(ValidationError, "hashed file is missing"):
            scan_lean_graph(
                self.paths,
                focus_paths={target_relative},
                focus_entity_id="ENT-SAMPLE",
            )

    def test_nested_gate_folder_belongs_to_nearest_manifest(self) -> None:
        child_dir = (
            self.root / "lean" / "ProofEngineGates" / "sample" / "Child"
        )
        write(
            child_dir / "Entry.lean",
            "import Demo.A\nnamespace Demo\ndef ChildGate : Prop := helper\n"
            "theorem closeChildProof : ChildGate := by trivial\nend Demo\n",
        )
        sample_manifest_path = (
            self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        )
        child_manifest = json.loads(sample_manifest_path.read_text(encoding="utf-8"))
        child_manifest["entity_id"] = "ENT-CHILD"
        child_manifest["canonical_name"] = "nested child exact gate"
        child_manifest["lean_contract"] = {
            "entry_module": "ProofEngineGates.sample.Child.Entry",
            "gate_declaration": "Demo.ChildGate",
            "close_declaration": "Demo.closeChildProof",
        }
        child_manifest["proof_contract"]["recipe"][0]["output_type"] = (
            "Demo.ChildGate"
        )
        child_manifest["proof_contract"]["recipe"][0]["produces"] = (
            "Demo.closeChildProof"
        )
        write_entity_manifest(child_dir / "gate.json", child_manifest)
        main_path = self.root / "lean" / "Demo" / "Main.lean"
        main_path.write_text(
            "import Demo.A\nimport ProofEngineGates.sample.Entry\n"
            "import ProofEngineGates.sample.Child.Entry\n"
            "namespace Demo\ntheorem main (_h : SampleGate) : helper := by trivial\n"
            "end Demo\n",
            encoding="utf-8",
        )

        report = scan_lean_graph(self.paths)
        self.assertFalse(
            any("gate folders may not nest" in error for error in report.errors),
            report.errors,
        )
        entities = {
            row["entity_id"]: row for row in report.payload["semantic_entities"]
        }
        self.assertIn("ENT-CHILD", entities)
        self.assertEqual(
            entities["ENT-CHILD"]["folder"],
            "lean/ProofEngineGates/sample/Child",
        )
        self.assertEqual(
            _entity_owned_lean_sources(sample_manifest_path.parent, "gate.json"),
            [(sample_manifest_path.parent / "Entry.lean").resolve()],
        )

    def test_gate_output_accepts_only_declared_child_gate_dependency(self) -> None:
        component = {
            "producer_entity_id": "ENT-PARENT",
            "planned_declaration": "Demo.closeParent",
            "materialization_kind": "close-theorem",
        }
        contracts = {
            "ENT-PARENT": {
                "close_declaration": "Demo.closeParent",
                "dependency_gate_declarations": frozenset({"Demo.ChildGate"}),
            }
        }
        self.assertTrue(
            _is_declared_producer_child_gate_dependency(
                component,
                "Demo.ChildGate",
                dependency_is_gate=True,
                producer_contracts=contracts,
            )
        )
        self.assertFalse(
            _is_declared_producer_child_gate_dependency(
                component,
                "Demo.UnrelatedGate",
                dependency_is_gate=True,
                producer_contracts=contracts,
            )
        )

    def tearDown(self) -> None:
        self.coverage_refresh_patcher.stop()
        self.temp.cleanup()

    def test_expansion_direct_components_exclude_basis_and_recipe_closure(self) -> None:
        manifest = {
            "mathematical_definition": {
                "semantic_profile": {
                    "component_ids": {
                        "object": ["SEM-DIRECT-OBJECT", "SEM-SHARED"],
                        "scope": "SEM-SHARED",
                        "normalization": "SEM-DIRECT-NORMALIZATION",
                    }
                }
            },
            "assembly_basis": [
                {"component_ids": ["SEM-BASIS-ONLY"]}
            ],
            "proof_contract": {
                "recipe": [
                    {"output_component_ids": ["SEM-RECIPE-CLOSURE-ONLY"]}
                ]
            },
        }
        self.assertEqual(
            _semantic_profile_component_ids(manifest),
            [
                "SEM-DIRECT-NORMALIZATION",
                "SEM-DIRECT-OBJECT",
                "SEM-SHARED",
            ],
        )

    def test_failed_attestation_rollback_is_manifest_generation_scoped(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        config = _load_config(self.paths)
        manifest_path = (
            self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        )
        original = manifest_path.read_bytes()
        candidate_manifest = json.loads(original.decode("utf-8"))
        candidate_manifest["canonical_name"] = "candidate reviewed name"
        candidate = canonical_bytes(candidate_manifest)
        manifest_path.write_bytes(candidate)

        with patch(
            "proof_engine.cli.upgrade_legacy_lean_plan_for_claims",
            side_effect=ValidationError("focused validation failed"),
        ):
            with self.assertRaises(ValidationError):
                _validate_attestation_in_current_scope(
                    self.paths,
                    config,
                    entity_id="ENT-SAMPLE",
                    manifest_path=manifest_path,
                    original_manifest=original,
                    expected_manifest=candidate,
                )
        self.assertEqual(manifest_path.read_bytes(), original)

        # A proofreader may legitimately publish a newer generation while the
        # focused validation is running.  The failed transaction owns only its
        # exact candidate and must never overwrite that concurrent edit.
        manifest_path.write_bytes(candidate)
        concurrent_manifest = json.loads(candidate.decode("utf-8"))
        concurrent_manifest["canonical_name"] = "concurrent proofreading edit"
        concurrent = canonical_bytes(concurrent_manifest)

        def concurrent_failure(*_args: object, **_kwargs: object) -> object:
            manifest_path.write_bytes(concurrent)
            raise ValidationError("focused validation failed after concurrent edit")

        with patch(
            "proof_engine.cli.upgrade_legacy_lean_plan_for_claims",
            side_effect=concurrent_failure,
        ):
            with self.assertRaises(ValidationError):
                _validate_attestation_in_current_scope(
                    self.paths,
                    config,
                    entity_id="ENT-SAMPLE",
                    manifest_path=manifest_path,
                    original_manifest=original,
                    expected_manifest=candidate,
                )
        self.assertEqual(manifest_path.read_bytes(), concurrent)

    def test_recipe_foundations_union_every_basis_row_independent_of_order(self) -> None:
        rows = [
            {
                "declaration": "Demo.firstBasis",
                "signature_foundation_declarations": ["Mathlib.Foundation.One"],
            },
            {
                "declaration": "Demo.secondBasis",
                "signature_foundation_declarations": [
                    "Mathlib.Foundation.Two",
                    "Mathlib.Foundation.One",
                ],
            },
        ]
        expected = [
            "Mathlib.Foundation.Explicit",
            "Mathlib.Foundation.One",
            "Mathlib.Foundation.Two",
        ]
        self.assertEqual(
            _recipe_foundation_declarations(
                ["Mathlib.Foundation.Explicit"],
                rows,
            ),
            expected,
        )
        self.assertEqual(
            _recipe_foundation_declarations(
                ["Mathlib.Foundation.Explicit"],
                list(reversed(rows)),
            ),
            expected,
        )

    def test_current_receipt_seals_focused_kernel_dependency_plan(self) -> None:
        config = _load_config(self.paths)
        manifest = (
            self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        )
        unit_dir = manifest.parent
        receipt = unit_dir / "kernel-receipt.json"
        fingerprint = "fixture-semantic-fingerprint"
        close = "Demo.closeSampleProof"
        receipt.write_bytes(
            canonical_bytes(
                {
                    "entity_id": "ENT-SAMPLE",
                    "close_declaration": close,
                    "manifest_sha256": sha256_file(manifest),
                    "semantic_fingerprint": fingerprint,
                }
            )
        )
        statuses = {
            "ENT-SAMPLE": {
                "state": "kernel-only",
                "close_declaration": close,
                "kernel_evidence": {
                    "receipt_path": receipt.relative_to(self.root).as_posix(),
                    "receipt_sha256": sha256_file(receipt),
                },
            }
        }
        with patch("proof_engine.lean_entities.validate_kernel_receipt_contract"):
            self.assertTrue(
                _is_current_sealed_kernel_dependency(
                    self.paths,
                    config,
                    statuses=statuses,
                    entity_id="ENT-SAMPLE",
                    focus_entity_id="ENT-PARENT",
                    manifest=manifest,
                    unit_dir=unit_dir,
                    entry_module="ProofEngineGates.sample.Entry",
                    planned_close=close,
                    semantic_fingerprint=fingerprint,
                )
            )
            manifest.write_text(
                manifest.read_text(encoding="utf-8") + "\n",
                encoding="utf-8",
            )
            self.assertFalse(
                _is_current_sealed_kernel_dependency(
                    self.paths,
                    config,
                    statuses=statuses,
                    entity_id="ENT-SAMPLE",
                    focus_entity_id="ENT-PARENT",
                    manifest=manifest,
                    unit_dir=unit_dir,
                    entry_module="ProofEngineGates.sample.Entry",
                    planned_close=close,
                    semantic_fingerprint=fingerprint,
                )
            )

    def test_sealed_child_gate_cone_covers_only_explicit_current_children(self) -> None:
        direct = {
            "Demo.ChildGate": {"Demo.sharedInterface"},
            "Demo.sharedInterface": {"Demo.childImplementation"},
            "Demo.UnsealedGate": {"Demo.unsealedImplementation"},
            "Demo.UnrelatedGate": {"Demo.unrelatedImplementation"},
        }
        entity = {"depends_on": ["ENT-CHILD", "ENT-UNSEALED"]}
        entity_index = {
            "ENT-CHILD": {
                "gate_declaration": "Demo.ChildGate",
                "sealed_kernel_dependency": True,
            },
            "ENT-UNSEALED": {
                "gate_declaration": "Demo.UnsealedGate",
                "sealed_kernel_dependency": False,
            },
            "ENT-UNRELATED": {
                "gate_declaration": "Demo.UnrelatedGate",
                "sealed_kernel_dependency": True,
            },
        }
        self.assertEqual(
            _sealed_child_gate_implementation_cone(entity, entity_index, direct),
            {
                "Demo.ChildGate",
                "Demo.sharedInterface",
                "Demo.childImplementation",
            },
        )

    def test_plan_is_lightweight_then_entity_is_buildable(self) -> None:
        report = freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        entity = report.payload["semantic_entities"][0]
        self.assertTrue(entity["actionable"])
        self.assertTrue(entity["execution_ready"])
        self.assertTrue(entity["materialized"])
        self.assertEqual(entity["lifecycle_phase"], "kernelization-ready")
        self.assertEqual(report.payload["summary"]["decomposed_open_entity_count"], 0)
        self.assertEqual(
            report.payload["summary"]["kernelization_ready_entity_count"], 1
        )
        build_report, build_entity, _ = entity_build_target(self.paths, "ENT-SAMPLE")
        self.assertFalse(build_report.errors)
        self.assertEqual(build_entity["derived_dependencies"], [])
        self.assertEqual(build_entity["proof_cone_local_declaration_count"], 0)

    def test_whole_tree_scan_quarantines_one_invalid_component_row(self) -> None:
        registry_path = (
            self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
        )
        registry = json.loads(registry_path.read_text(encoding="utf-8"))
        registry["components"].append(
            {
                "id": "SEM-DEMO-BROKEN-AMBIENT",
                "evidence_kind": "gate-output-definition",
                "producer_entity_id": "ENT-BROKEN-AMBIENT",
                "planned_declaration": "Demo.missingAmbientClose",
                "reference_id": "",
                "definition": (
                    "An intentionally malformed ambient output used to test diagnostic isolation."
                ),
                "roles": ["object"],
            }
        )
        registry_path.write_bytes(canonical_bytes(registry))
        report = scan_lean_graph(self.paths)
        self.assertTrue(
            any(
                "SEM-DEMO-BROKEN-AMBIENT.reference_id" in error
                for error in report.errors
            ),
            report.errors,
        )
        self.assertIn(
            "ENT-SAMPLE",
            {row["entity_id"] for row in report.payload["semantic_entities"]},
        )
        self.assertFalse(
            any("names unknown component SEM-DEMO-HELPER" in error for error in report.errors),
            report.errors,
        )

    def test_entity_work_claim_is_exclusive_visible_and_releasable(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        row = claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="agent-one",
            mode="kernelization",
            lease_minutes=30,
        )
        self.assertEqual(row["agent_id"], "agent-one")
        report = scan_lean_graph(self.paths)
        entity = report.payload["semantic_entities"][0]
        self.assertTrue(entity["occupied"])
        self.assertEqual(entity["work_claims"][0]["agent_id"], "agent-one")
        with self.assertRaisesRegex(Exception, "already claimed by agent-one"):
            claim_lean_entity(
                self.paths,
                entity_id="ENT-SAMPLE",
                agent_id="agent-two",
                mode="kernelization",
            )
        release_lean_entity_claim(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="agent-one",
        )
        released = scan_lean_graph(self.paths).payload["semantic_entities"][0]
        self.assertFalse(released["occupied"])

    def test_eq_symmetry_review_parser_requires_one_identical_telescope(self) -> None:
        forward = _gate_forall_equality_parts(
            "forall (x : Nat) (h : x = x), (f x + 1) = g x"
        )
        reverse = _gate_forall_equality_parts(
            "forall (x : Nat) (h : x = x), g x = (f x + 1)"
        )
        changed_telescope = _gate_forall_equality_parts(
            "forall (x : Int) (h : x = x), g x = (f x + 1)"
        )

        self.assertIsNotNone(forward)
        self.assertIsNotNone(reverse)
        self.assertIsNotNone(changed_telescope)
        assert forward is not None and reverse is not None
        assert changed_telescope is not None
        self.assertEqual(forward[0], reverse[0])
        self.assertEqual(forward[1], reverse[2])
        self.assertEqual(forward[2], reverse[1])
        self.assertNotEqual(forward[0], changed_telescope[0])

    def test_eq_symmetry_retirement_records_adapter_in_consumer_recipe(self) -> None:
        remote = self.root / ".eq-symm-archive.git"
        subprocess.run(["git", "init", "--bare", "-q", str(remote)], check=True)
        subprocess.run(
            ["git", "remote", "add", "origin", str(remote)],
            cwd=self.root,
            check=True,
        )
        sample_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        sample = json.loads(sample_path.read_text(encoding="utf-8"))

        forward = json.loads(json.dumps(sample))
        forward["entity_id"] = "ENT-SAMPLE-EQ-FORWARD"
        forward["canonical_name"] = "sample forward equality"
        forward["mathematical_definition"]["statement"] = "For every x, x + 0 = x."
        forward["lean_contract"] = {
            "entry_module": "ProofEngineGates.SampleEqForward.Entry",
            "gate_declaration": "Demo.SampleEqForwardGate",
            "close_declaration": "Demo.closeSampleEqForward",
        }
        forward_path = (
            self.root / "lean" / "ProofEngineGates" / "sample-eq-forward" / "gate.json"
        )
        forward_path.parent.mkdir(parents=True)
        write_entity_manifest(forward_path, forward)
        write(
            forward_path.parent / "WORKCARD.md",
            "```lean\ndef SampleEqForwardGate : Prop :=\n  forall (x : Nat), (x + 0) = x\n```\n",
        )

        reverse = json.loads(json.dumps(forward))
        reverse["entity_id"] = "ENT-SAMPLE-EQ-REVERSE"
        reverse["canonical_name"] = "sample reverse equality"
        reverse["mathematical_definition"]["statement"] = "For every x, x = x + 0."
        reverse["lean_contract"] = {
            "entry_module": "ProofEngineGates.SampleEqReverse.Entry",
            "gate_declaration": "Demo.SampleEqReverseGate",
            "close_declaration": "Demo.closeSampleEqReverse",
        }
        reverse_path = (
            self.root / "lean" / "ProofEngineGates" / "sample-eq-reverse" / "gate.json"
        )
        reverse_path.parent.mkdir(parents=True)
        write_entity_manifest(reverse_path, reverse)
        write(
            reverse_path.parent / "WORKCARD.md",
            "```lean\ndef SampleEqReverseGate : Prop :=\n  forall (x : Nat), x = (x + 0)\n```\n",
        )

        consumer = json.loads(json.dumps(sample))
        consumer["entity_id"] = "ENT-SAMPLE-EQ-CONSUMER"
        consumer["canonical_name"] = "sample reverse equality consumer"
        consumer["dependencies"] = [
            {
                "entity_id": "ENT-SAMPLE-EQ-REVERSE",
                "reference_id": "REF-SAMPLE",
                "role": "consume the reverse equality",
            }
        ]
        consumer["proof_contract"]["recipe"][0]["uses"] = [
            "gate:ENT-SAMPLE-EQ-REVERSE"
        ]
        consumer_path = (
            self.root / "lean" / "ProofEngineGates" / "sample-eq-consumer" / "gate.json"
        )
        consumer_path.parent.mkdir(parents=True)
        write_entity_manifest(consumer_path, consumer)
        write(
            consumer_path.parent / "WORKCARD.md",
            "import ProofEngineGates.SampleEqReverse.Entry\nUse ENT-SAMPLE-EQ-REVERSE.\n",
        )
        legacy_consumer = json.loads(json.dumps(consumer))
        legacy_consumer["entity_id"] = "ENT-SAMPLE-EQ-LEGACY-CONSUMER"
        legacy_consumer["canonical_name"] = "sample legacy reverse equality consumer"
        legacy_consumer["proof_contract"].pop("recipe", None)
        legacy_path = (
            self.root
            / "lean"
            / "ProofEngineGates"
            / "sample-eq-legacy-consumer"
            / "gate.json"
        )
        legacy_path.parent.mkdir(parents=True)
        write_entity_manifest(legacy_path, legacy_consumer)
        write(
            legacy_path.parent / "WORKCARD.md",
            "import ProofEngineGates.SampleEqReverse.Entry\nUse ENT-SAMPLE-EQ-REVERSE.\n",
        )

        audit = audit_lean_semantic_duplicates(self.paths)
        self.assertEqual(
            audit["eq_symmetry_candidates"],
            [
                {
                    "left_entity_id": "ENT-SAMPLE-EQ-FORWARD",
                    "right_entity_id": "ENT-SAMPLE-EQ-REVERSE",
                    "left_workcard": "lean/ProofEngineGates/sample-eq-forward/WORKCARD.md",
                    "right_workcard": "lean/ProofEngineGates/sample-eq-reverse/WORKCARD.md",
                    "adapter": "Eq.symm",
                }
            ],
        )
        legacy_reverse = json.loads(reverse_path.read_text(encoding="utf-8"))
        legacy_reverse["mathematical_definition"].pop("semantic_profile", None)
        reverse_path.write_bytes(canonical_bytes(legacy_reverse))
        result = retire_lean_semantic_duplicate(
            self.paths,
            canonical_entity_id="ENT-SAMPLE-EQ-FORWARD",
            duplicate_entity_id="ENT-SAMPLE-EQ-REVERSE",
            reviewer_id="eq-symm-reviewer",
            reason="the reverse equality is consumed through the canonical equality by Eq.symm",
            reviewed_equivalence_adapter="eq-symm",
        )

        self.assertEqual(
            result["equivalence_review"]["mode"],
            "machine-checked-eq-symm-adapter",
        )
        consumer_after = json.loads(consumer_path.read_text(encoding="utf-8"))
        self.assertEqual(
            consumer_after["dependencies"][0]["entity_id"],
            "ENT-SAMPLE-EQ-FORWARD",
        )
        step = consumer_after["proof_contract"]["recipe"][0]
        self.assertEqual(step["uses"], ["gate:ENT-SAMPLE-EQ-FORWARD"])
        self.assertTrue(any("Eq.symm" in item for item in step["semantic_transports"]))
        consumer_workcard = (consumer_path.parent / "WORKCARD.md").read_text(
            encoding="utf-8"
        )
        self.assertIn("import ProofEngineGates.SampleEqForward.Entry", consumer_workcard)
        self.assertIn("apply `Eq.symm`", consumer_workcard)
        legacy_after = json.loads(legacy_path.read_text(encoding="utf-8"))
        self.assertIn(
            "applying Eq.symm",
            legacy_after["proof_contract"]["acceptance"],
        )
        self.assertFalse(reverse_path.is_file())

    def test_exact_duplicate_is_consumed_quarantined_and_notifies_old_owner(self) -> None:
        remote = self.root / ".dedup-archive.git"
        subprocess.run(["git", "init", "--bare", "-q", str(remote)], check=True)
        subprocess.run(
            ["git", "remote", "add", "origin", str(remote)],
            cwd=self.root,
            check=True,
        )
        canonical_path = (
            self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        )
        canonical = json.loads(canonical_path.read_text(encoding="utf-8"))
        duplicate = json.loads(json.dumps(canonical))
        duplicate["entity_id"] = "ENT-SAMPLE-DUPLICATE"
        duplicate["canonical_name"] = "renamed duplicate sample gate"
        duplicate["lean_contract"] = {
            "entry_module": "ProofEngineGates.SampleDuplicate.Entry",
            "gate_declaration": "Demo.SampleDuplicateGate",
            "close_declaration": "Demo.closeSampleDuplicateProof",
        }
        duplicate_path = (
            self.root
            / "lean"
            / "ProofEngineGates"
            / "sample-duplicate"
            / "gate.json"
        )
        duplicate_path.parent.mkdir(parents=True)
        write_entity_manifest(duplicate_path, duplicate)
        write(
            duplicate_path.parent / "WORKCARD.md",
            "# ENT-SAMPLE-DUPLICATE\n\nThis route must be retired.\n",
        )

        consumer = json.loads(json.dumps(canonical))
        consumer["entity_id"] = "ENT-SAMPLE-CONSUMER"
        consumer["canonical_name"] = "sample duplicate consumer"
        consumer["mathematical_definition"]["statement"] = (
            "The sample proposition is consumed by a distinct parent."
        )
        consumer["dependencies"] = [
            {
                "entity_id": "ENT-SAMPLE-DUPLICATE",
                "reference_id": "REF-SAMPLE",
                "role": "consume the exact sample proposition",
            }
        ]
        consumer["proof_contract"]["acceptance"] = (
            "Consume Demo.SampleDuplicateGate through "
            "Demo.closeSampleDuplicateProof from "
            "ProofEngineGates.SampleDuplicate.Entry."
        )
        consumer_path = (
            self.root
            / "lean"
            / "ProofEngineGates"
            / "sample-consumer"
            / "gate.json"
        )
        consumer_path.parent.mkdir(parents=True)
        write_entity_manifest(consumer_path, consumer)
        write(
            consumer_path.parent / "WORKCARD.md",
            (
                "import ProofEngineGates.SampleDuplicate.Entry\n"
                "Use `ENT-SAMPLE-DUPLICATE` as the exact child.\n"
                "Use `Demo.SampleDuplicateGate` and `Demo.closeSampleDuplicateProof`.\n"
                "Do not rewrite the distinct `ENT-SAMPLE-DUPLICATE-CHILD` id.\n"
            ),
        )
        incomplete_consumer = json.loads(json.dumps(consumer))
        incomplete_consumer["entity_id"] = "ENT-SAMPLE-INCOMPLETE-CONSUMER"
        incomplete_consumer.pop("semantic_profile", None)
        incomplete_path = (
            self.root
            / "lean"
            / "ProofEngineGates"
            / "sample-incomplete-consumer"
            / "gate.json"
        )
        incomplete_path.parent.mkdir(parents=True)
        incomplete_path.write_bytes(canonical_bytes(incomplete_consumer))

        audit = audit_lean_semantic_duplicates(self.paths)
        group = next(
            row
            for row in audit["exact_duplicate_groups"]
            if {
                item["entity_id"] for item in row["entities"]
            }
            == {"ENT-SAMPLE", "ENT-SAMPLE-DUPLICATE"}
        )
        self.assertEqual(len(group["entities"]), 2)

        result = retire_lean_semantic_duplicate(
            self.paths,
            canonical_entity_id="ENT-SAMPLE",
            duplicate_entity_id="ENT-SAMPLE-DUPLICATE",
            reviewer_id="dedup-test-reviewer",
            reason="the schema-3 semantic fingerprints and exact target are identical",
        )

        self.assertFalse(result["already_retired"])
        self.assertFalse(duplicate_path.is_file())
        marker = duplicate_path.parent / "RETIREMENT.json"
        self.assertTrue(marker.is_file())
        marker_payload = json.loads(marker.read_text(encoding="utf-8"))
        self.assertEqual(marker_payload["canonical_entity_id"], "ENT-SAMPLE")
        consumer_after = json.loads(consumer_path.read_text(encoding="utf-8"))
        self.assertEqual(
            consumer_after["dependencies"][0]["entity_id"], "ENT-SAMPLE"
        )
        self.assertEqual(
            consumer_after["proof_contract"]["acceptance"],
            "Consume Demo.SampleGate through Demo.closeSampleProof from "
            "ProofEngineGates.sample.Entry.",
        )
        incomplete_after = json.loads(incomplete_path.read_text(encoding="utf-8"))
        self.assertEqual(
            incomplete_after["dependencies"][0]["entity_id"], "ENT-SAMPLE"
        )
        self.assertIn(
            "ENT-SAMPLE",
            (consumer_path.parent / "WORKCARD.md").read_text(encoding="utf-8"),
        )
        self.assertNotIn(
            "ENT-SAMPLE-DUPLICATE",
            (consumer_path.parent / "WORKCARD.md")
            .read_text(encoding="utf-8")
            .splitlines()[0],
        )
        self.assertIn(
            "ENT-SAMPLE-DUPLICATE-CHILD",
            (consumer_path.parent / "WORKCARD.md").read_text(encoding="utf-8"),
        )
        consumer_workcard = (consumer_path.parent / "WORKCARD.md").read_text(
            encoding="utf-8"
        )
        self.assertIn("import ProofEngineGates.sample.Entry", consumer_workcard)
        self.assertIn("Demo.SampleGate", consumer_workcard)
        self.assertIn("Demo.closeSampleProof", consumer_workcard)
        self.assertNotIn("ProofEngineGates.SampleDuplicate.Entry", consumer_workcard)
        self.assertNotIn("Demo.SampleDuplicateGate", consumer_workcard)
        self.assertNotIn("Demo.closeSampleDuplicateProof", consumer_workcard)
        self.assertIsNone(result["quarantine_path"])
        self.assertTrue(result["local_archived_copy_deleted"])
        archive = result["remote_archive"]
        advertised = subprocess.run(
            ["git", "ls-remote", "origin", archive["ref"]],
            cwd=self.root,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            check=True,
        ).stdout
        self.assertIn(archive["commit"], advertised)
        retired_registry = json.loads(
            (self.root / "lean" / "ProofEngineGates" / "retired-entities.json")
            .read_text(encoding="utf-8")
        )
        retired_row = retired_registry["retired_entities"]["ENT-SAMPLE-DUPLICATE"]
        self.assertIsNone(retired_row["quarantine_path"])
        self.assertTrue(retired_row["local_archived_copy_deleted"])
        retry = retire_lean_semantic_duplicate(
            self.paths,
            canonical_entity_id="ENT-SAMPLE",
            duplicate_entity_id="ENT-SAMPLE-DUPLICATE",
            reviewer_id="dedup-test-reviewer",
            reason="the schema-3 semantic fingerprints and exact target are identical",
        )
        self.assertTrue(retry["already_retired"])
        self.assertEqual(
            retry["reconciliation"]["changed_consumer_entity_ids"], []
        )
        with self.assertRaisesRegex(
            ValidationError,
            "retired as an exact duplicate of ENT-SAMPLE",
        ):
            claim_lean_entity(
                self.paths,
                entity_id="ENT-SAMPLE-DUPLICATE",
                agent_id="stale-owner",
                mode="kernelization",
            )

    def test_claim_milestone_commits_only_owned_gate_scope(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="milestone-owner",
            mode="kernelization",
        )
        entry = self.root / "lean" / "ProofEngineGates" / "sample" / "Entry.lean"
        entry.write_text(
            entry.read_text(encoding="utf-8") + "-- owned milestone note\n",
            encoding="utf-8",
        )
        ambient = self.root / "ambient-inflight.txt"
        write(ambient, "must remain outside the milestone commit\n")

        milestone = milestone_lean_entity_claim(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="milestone-owner",
            message="proof: exact sample checkpoint",
        )

        self.assertTrue(milestone["created_commit"])
        committed = subprocess.run(
            ["git", "show", "--format=", "--name-only", milestone["commit"]],
            cwd=self.root,
            check=True,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
        ).stdout.splitlines()
        self.assertIn("lean/ProofEngineGates/sample/Entry.lean", committed)
        self.assertNotIn("ambient-inflight.txt", committed)
        self.assertTrue(ambient.is_file())
        scoped_status = subprocess.run(
            [
                "git",
                "status",
                "--porcelain=v1",
                "--",
                "lean/ProofEngineGates/sample",
            ],
            cwd=self.root,
            check=True,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
        ).stdout
        self.assertEqual(scoped_status, "")
        claims = json.loads(
            (self.root / ".proof-engine" / "data" / "lean-entity-claims.json")
            .read_text(encoding="utf-8")
        )["claims"]
        self.assertIn("ENT-SAMPLE", claims)
        self.assertEqual(
            claims["ENT-SAMPLE"]["last_git_milestone"]["commit"],
            milestone["commit"],
        )

    def test_parked_review_owner_can_milestone_exact_gate_scope(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        config = _load_config(self.paths)
        atomic_write(
            config.entity_claims_path,
            canonical_bytes({"schema_version": 1, "claims": {}}),
        )
        atomic_write(
            config.entity_status_path,
            canonical_bytes(
                {
                    "schema_version": 1,
                    "entities": {
                        "ENT-SAMPLE": {
                            "state": "open",
                            "owner_continuity": {
                                "schema_version": 1,
                                "owner_agent_id": "parked-reviewer",
                                "phase": "reviewed-awaiting-dependencies",
                                "blocked_by_entity_ids": ["ENT-CHILD"],
                                "expires_at": "2099-01-01T00:00:00+00:00",
                            },
                        }
                    },
                }
            ),
        )
        review = self.root / "lean" / "ProofEngineGates" / "sample" / "ATOMIC_REVIEW.md"
        write(review, "Independent review PASS.\n")

        with self.assertRaisesRegex(ValidationError, "not actively claimed"):
            milestone_lean_entity_claim(
                self.paths,
                entity_id="ENT-SAMPLE",
                agent_id="different-reviewer",
                message="proof: must not steal parked evidence",
            )

        milestone = milestone_lean_entity_claim(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="parked-reviewer",
            message="proof: preserve parked review evidence",
        )

        self.assertTrue(milestone["created_commit"])
        self.assertFalse(
            json.loads(config.entity_claims_path.read_text(encoding="utf-8"))["claims"]
        )
        status = json.loads(
            config.entity_status_path.read_text(encoding="utf-8")
        )["entities"]["ENT-SAMPLE"]
        self.assertEqual(
            status["owner_continuity"]["last_git_milestone"]["commit"],
            milestone["commit"],
        )

    def test_claim_milestone_cleans_real_index_against_exact_cas_commit(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="moving-head-owner",
            mode="kernelization",
        )
        entry = self.root / "lean" / "ProofEngineGates" / "sample" / "Entry.lean"
        entry.write_text(
            entry.read_text(encoding="utf-8") + "-- exact CAS cleanup\n",
            encoding="utf-8",
        )

        from proof_engine import lean_graph as lean_graph_module

        original_run_git = lean_graph_module._run_git
        reset_commands: list[list[str]] = []

        def recording_run_git(root: Path, args: list[str], **kwargs: Any) -> str:
            if args and args[0] == "reset":
                reset_commands.append(list(args))
            return original_run_git(root, args, **kwargs)

        with patch.object(lean_graph_module, "_run_git", side_effect=recording_run_git):
            milestone = milestone_lean_entity_claim(
                self.paths,
                entity_id="ENT-SAMPLE",
                agent_id="moving-head-owner",
                message="proof: exact CAS cleanup",
            )

        self.assertEqual(len(reset_commands), 1)
        self.assertEqual(reset_commands[0][2], milestone["commit"])
        self.assertNotEqual(reset_commands[0][2], "HEAD")

    def test_claim_owns_preexisting_scoped_work_without_automatic_commit(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        entry = self.root / "lean" / "ProofEngineGates" / "sample" / "Entry.lean"
        entry.write_text(
            entry.read_text(encoding="utf-8") + "-- preserved before ownership\n",
            encoding="utf-8",
        )
        ambient = self.root / "ambient-before-claim.txt"
        write(ambient, "must not enter the claim baseline\n")

        claim = claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="baseline-owner",
            mode="kernelization",
        )

        milestone = claim["last_git_milestone"]
        self.assertEqual(milestone["outcome"], "claim-baseline")
        self.assertFalse(milestone["created_commit"])
        self.assertFalse(milestone["ledger_recorded"])
        self.assertEqual(milestone["recovery_source"], "owned-worktree-at-claim")
        self.assertEqual(
            milestone["scope_paths"], ["lean/ProofEngineGates/sample"]
        )
        self.assertTrue(
            entry.read_text(encoding="utf-8").endswith(
                "-- preserved before ownership\n"
            )
        )
        self.assertTrue(ambient.is_file())

    def test_release_commits_owned_work_before_dropping_claim(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="release-owner",
            mode="kernelization",
        )
        entry = self.root / "lean" / "ProofEngineGates" / "sample" / "Entry.lean"
        entry.write_text(
            entry.read_text(encoding="utf-8") + "-- preserved at release\n",
            encoding="utf-8",
        )

        milestone = release_lean_entity_claim(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="release-owner",
        )

        self.assertEqual(milestone["outcome"], "release")
        self.assertTrue(milestone["created_commit"])
        claims = json.loads(
            (self.root / ".proof-engine" / "data" / "lean-entity-claims.json")
            .read_text(encoding="utf-8")
        )["claims"]
        self.assertNotIn("ENT-SAMPLE", claims)

    def test_coverage_tracks_untracked_gate_work_and_claim_marks_scope_owned(
        self,
    ) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        owned_note = (
            self.root / "lean" / "ProofEngineGates" / "sample" / "DRAFT-NOTES.md"
        )
        unknown_note = (
            self.root
            / "lean"
            / "ProofEngineGates"
            / "UnknownConcurrentGate"
            / "DRAFT-NOTES.md"
        )
        write(owned_note, "owned but not yet claimed\n")
        write(unknown_note, "not registered and not claimed\n")

        before = lean_work_coverage(self.paths)
        sample = next(
            row for row in before["entities"] if row["entity_id"] == "ENT-SAMPLE"
        )
        self.assertEqual(sample["dirty_ownership_state"], "unclaimed")
        self.assertIn(
            "lean/ProofEngineGates/sample/DRAFT-NOTES.md",
            sample["git_dirty_paths"],
        )
        self.assertIn(
            "lean/ProofEngineGates/UnknownConcurrentGate/DRAFT-NOTES.md",
            before["unregistered_dirty_gate_paths"],
        )

        claim = claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="dirty-baseline-owner",
            mode="kernelization",
        )

        self.assertFalse(claim["last_git_milestone"]["created_commit"])
        after = lean_work_coverage(self.paths)
        sample = next(
            row for row in after["entities"] if row["entity_id"] == "ENT-SAMPLE"
        )
        self.assertEqual(sample["dirty_ownership_state"], "claimed")
        self.assertIn(
            "lean/ProofEngineGates/sample/DRAFT-NOTES.md",
            sample["git_dirty_paths"],
        )
        self.assertIn(
            "lean/ProofEngineGates/UnknownConcurrentGate/DRAFT-NOTES.md",
            after["unregistered_dirty_gate_paths"],
        )

    def test_coverage_publishes_dynamic_root_progress_snapshot(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])

        coverage = lean_work_coverage(self.paths)
        progress = coverage["progress"]

        self.assertEqual(progress["root"]["total"], 1)
        self.assertEqual(progress["root"]["kernel_only"], 0)
        self.assertEqual(progress["root"]["remaining"], 1)
        self.assertEqual(
            progress["root"]["remaining_by_manifest_kind"]["atomic"], 1
        )
        self.assertNotIn("remaining_by_kind", progress["root"])
        self.assertNotIn("claimed", progress["root"])
        self.assertNotIn("preflight_ready_now", progress["root"])
        self.assertEqual(progress["root"]["active_claim_records"], 0)
        self.assertEqual(progress["root"]["effectively_claimed_entities"], 0)
        self.assertEqual(progress["root"]["expansions"]["required"], 0)
        self.assertEqual(progress["root"]["corrections"]["required"], 0)
        self.assertEqual(progress["root"]["preflight_cache_current_now"], 0)
        self.assertEqual(
            progress["root"]["unique_blocked"],
            progress["root"]["dependency_blocked"]
            + progress["root"]["metadata_blocked"]
            - progress["root"]["dependency_and_metadata_blocked"],
        )
        self.assertEqual(progress["root"]["completion_percent"], 0.0)
        self.assertEqual(coverage["summary"]["root_remaining_entity_count"], 1)
        generated = self.root / ".proof-engine" / "generated"
        progress_json = json.loads(
            (generated / "lean-progress.json").read_text(encoding="utf-8")
        )
        self.assertEqual(progress_json["progress"]["root"]["remaining"], 1)
        self.assertIn("plan", progress_json["progress"])
        self.assertNotIn("new_live_entity_ids", progress_json["progress"]["plan"])
        self.assertIn(
            "dependency_and_metadata_blocked",
            progress_json["progress"]["root"],
        )
        self.assertIn(
            "kernel-only: **0 / 1**",
            (generated / "lean-progress.md").read_text(encoding="utf-8"),
        )
        self.assertEqual(
            main(
                [
                    "--project",
                    str(self.root),
                    "lean",
                    "progress",
                    "--json",
                ]
            ),
            0,
        )

    def test_pre_commit_rejects_direct_gate_commit_outside_milestone(self) -> None:
        self.assertEqual(
            main(["--project", str(self.root), "lean", "install-hook"]),
            0,
        )
        entry = self.root / "lean" / "ProofEngineGates" / "sample" / "Entry.lean"
        entry.write_text(
            entry.read_text(encoding="utf-8") + "-- direct commit must fail\n",
            encoding="utf-8",
        )
        subprocess.run(
            ["git", "add", "lean/ProofEngineGates/sample/Entry.lean"],
            cwd=self.root,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            check=True,
        )

        completed = subprocess.run(
            ["git", "commit", "-m", "forbidden direct gate commit"],
            cwd=self.root,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            check=False,
        )

        self.assertNotEqual(completed.returncode, 0)
        self.assertIn(
            "ProofEngineGates changes must be committed by lean work milestone",
            completed.stderr,
        )

    def test_backfill_kernel_milestone_commits_legacy_verified_scope(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        status_path = self.root / ".proof-engine" / "data" / "lean-entity-status.json"
        status_path.write_bytes(
            canonical_bytes(
                {
                    "schema_version": 1,
                    "entities": {
                        "ENT-SAMPLE": {
                            "state": "kernel-only",
                            "close_declaration": "Demo.closeSampleProof",
                            "kernel_evidence": {"legacy_fixture": True},
                        }
                    },
                }
            )
        )
        note = (
            self.root / "lean" / "ProofEngineGates" / "sample" / "LEGACY-RECEIPT.md"
        )
        write(note, "already verified before Git milestones existed\n")

        with patch(
            "proof_engine.lean_graph._operational_kernel_evidence_error",
            return_value=None,
        ):
            milestone = backfill_kernel_git_milestone(
                self.paths,
                entity_id="ENT-SAMPLE",
                agent_id="migration-owner",
            )

        self.assertEqual(milestone["outcome"], "kernel-milestone-backfill")
        self.assertTrue(milestone["created_commit"])
        status = json.loads(status_path.read_text(encoding="utf-8"))["entities"][
            "ENT-SAMPLE"
        ]
        self.assertEqual(status["git_milestone"]["commit"], milestone["commit"])
        committed = subprocess.run(
            ["git", "show", "--format=", "--name-only", milestone["commit"]],
            cwd=self.root,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            check=True,
        ).stdout.splitlines()
        self.assertIn(
            "lean/ProofEngineGates/sample/LEGACY-RECEIPT.md",
            committed,
        )

    def test_operational_frontier_survives_ambient_manifest_damage(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        damaged = (
            self.root
            / "lean"
            / "ProofEngineGates"
            / "ambient-damaged"
            / "gate.json"
        )
        write(damaged, "{ this is an in-flight manifest")
        coverage = lean_work_coverage(self.paths)
        self.assertEqual(coverage["summary"]["manifest_entity_count"], 1)
        self.assertEqual(coverage["summary"]["operational_diagnostic_count"], 1)
        self.assertTrue(coverage["operational_diagnostics"])
        self.assertTrue(
            (self.root / ".proof-engine" / "generated" / "lean-work-graph.mmd").is_file()
        )
        self.assertTrue(
            (self.root / ".proof-engine" / "generated" / "lean-work-frontier.mmd").is_file()
        )
        with patch(
            "proof_engine.cli.scan_lean_graph",
            side_effect=AssertionError("default frontier must not run the strict scanner"),
        ):
            self.assertEqual(
                main(
                    [
                        "--project",
                        str(self.root),
                        "lean",
                        "frontier",
                    ]
                ),
                2,
            )
            self.assertEqual(
                main(
                    [
                        "--project",
                        str(self.root),
                        "lean",
                        "status",
                    ]
                ),
                2,
            )

    def test_operational_frontier_keeps_snapshot_age_out_of_work_phases(
        self,
    ) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        sample_path = (
            self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        )
        sample = json.loads(sample_path.read_text(encoding="utf-8"))
        child = json.loads(json.dumps(sample))
        child["entity_id"] = "ENT-NEW-LIVE-CHILD"
        child["canonical_name"] = "new live child outside the frozen plan"
        child_path = (
            self.root
            / "lean"
            / "ProofEngineGates"
            / "new-live-child"
            / "gate.json"
        )
        child_path.parent.mkdir(parents=True)
        write_entity_manifest(child_path, child)
        sample["dependencies"] = [
            {
                "entity_id": "ENT-NEW-LIVE-CHILD",
                "role": "a concurrently added child that has not been frozen",
                "reference_id": "REF-SAMPLE",
            }
        ]
        write_entity_manifest(sample_path, sample)

        coverage = lean_work_coverage(self.paths)
        rows = {row["entity_id"]: row for row in coverage["entities"]}
        self.assertTrue(rows["ENT-NEW-LIVE-CHILD"]["root_reachable"])
        self.assertEqual(
            rows["ENT-NEW-LIVE-CHILD"]["lifecycle_phase"], "kernelization-ready"
        )
        self.assertEqual(
            rows["ENT-NEW-LIVE-CHILD"]["tool_metadata_state"], "unfrozen-live"
        )
        self.assertFalse(rows["ENT-NEW-LIVE-CHILD"]["dependency_ready"])
        self.assertFalse(rows["ENT-NEW-LIVE-CHILD"]["kernelization_claimable"])
        self.assertEqual(rows["ENT-SAMPLE"]["lifecycle_phase"], "decomposed-open")
        self.assertEqual(
            rows["ENT-SAMPLE"]["tool_metadata_state"], "contract-snapshot-stale"
        )
        self.assertFalse(rows["ENT-SAMPLE"]["kernelization_claimable"])
        self.assertEqual(coverage["summary"]["kernelization_ready_entity_count"], 1)

    def test_kernelization_claim_rejects_manifest_drift_before_writing_ownership(
        self,
    ) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        manifest_path = (
            self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        )
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["canonical_name"] = "drifted current target"
        write_entity_manifest(manifest_path, manifest)

        with self.assertRaisesRegex(
            Exception, "live manifest differs from its frozen contract"
        ):
            claim_lean_entity(
                self.paths,
                entity_id="ENT-SAMPLE",
                agent_id="kernel-worker",
                mode="kernelization",
            )
        claims = json.loads(
            (
                self.root / ".proof-engine" / "data" / "lean-entity-claims.json"
            ).read_text(encoding="utf-8")
        )
        self.assertEqual(claims["claims"], {})

    def test_missing_attestation_creates_review_task_and_blocks_kernelization(
        self,
    ) -> None:
        manifest_path = (
            self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        )
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest.pop("adversarial_atomicity_attestation", None)
        manifest_path.write_bytes(canonical_bytes(manifest))
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])

        row = lean_work_coverage(self.paths)["entities"][0]
        self.assertTrue(row["review_ready"])
        self.assertTrue(row["review_required"])
        self.assertFalse(row["claim_ready"])
        self.assertIn(
            "adversarial atomicity review is not signed for the current contract",
            row["claim_admission_blockers"],
        )
        with self.assertRaisesRegex(
            ValidationError, "adversarial atomicity review"
        ):
            claim_lean_entity(
                self.paths,
                entity_id="ENT-SAMPLE",
                agent_id="kernel-worker",
                mode="kernelization",
            )

    def test_scoped_metadata_reconcile_requires_explicit_live_contract_review(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        manifest_path = (
            self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        )
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["canonical_name"] = "reviewed current sample target"
        write_entity_manifest(manifest_path, manifest)

        self.assertEqual(
            main(
                [
                    "--project",
                    str(self.root),
                    "lean",
                    "plan",
                    "reconcile",
                    "--entity",
                    "ENT-SAMPLE",
                    "--apply",
                ]
            ),
            2,
        )
        self.assertFalse(
            next(
                row
                for row in lean_work_coverage(self.paths)["entities"]
                if row["entity_id"] == "ENT-SAMPLE"
            )["frozen_manifest_current"]
        )

        self.assertEqual(
            main(
                [
                    "--project",
                    str(self.root),
                    "lean",
                    "plan",
                    "reconcile",
                    "--entity",
                    "ENT-SAMPLE",
                    "--accept-live-contract",
                    "--apply",
                ]
            ),
            0,
        )
        repaired = next(
            row
            for row in lean_work_coverage(self.paths)["entities"]
            if row["entity_id"] == "ENT-SAMPLE"
        )
        self.assertTrue(repaired["frozen_manifest_current"])

    def test_reconcile_batch_adopts_decomposed_live_contract_without_blessing_drift(
        self,
    ) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        lock_path = self.root / ".proof-engine" / "data" / "lean-plan-lock.json"
        lock = json.loads(lock_path.read_text(encoding="utf-8"))
        lock["entity_contracts"].pop("ENT-SAMPLE")
        lock["compatibility_legacy_entity_ids"] = []
        lock_path.write_bytes(canonical_bytes(lock))

        self.assertEqual(
            main(
                [
                    "--project",
                    str(self.root),
                    "lean",
                    "plan",
                    "reconcile",
                    "--adopt-decomposed",
                    "--apply",
                ]
            ),
            0,
        )
        repaired = json.loads(lock_path.read_text(encoding="utf-8"))
        self.assertIn("ENT-SAMPLE", repaired["entity_contracts"])

        manifest_path = (
            self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        )
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["mathematical_definition"]["statement"] = (
            "A genuinely different mathematical target must remain review-gated."
        )
        write_entity_manifest(manifest_path, manifest)
        self.assertEqual(
            main(
                [
                    "--project",
                    str(self.root),
                    "lean",
                    "plan",
                    "reconcile",
                    "--adopt-decomposed",
                    "--apply",
                ]
            ),
            0,
        )
        drifted = next(
            row
            for row in lean_work_coverage(self.paths)["entities"]
            if row["entity_id"] == "ENT-SAMPLE"
        )
        self.assertFalse(drifted["frozen_manifest_current"])

    def test_claim_automatically_adopts_selected_entity_missing_from_compatibility_lock(
        self,
    ) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        lock_path = self.root / ".proof-engine" / "data" / "lean-plan-lock.json"
        lock = json.loads(lock_path.read_text(encoding="utf-8"))
        lock["entity_contracts"].pop("ENT-SAMPLE")
        lock["semantic_component_sha256s"] = {}
        lock_path.write_bytes(canonical_bytes(lock))

        claim = claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="kernel-worker",
            mode="kernelization",
        )
        self.assertEqual(claim["entity_id"], "ENT-SAMPLE")
        repaired = json.loads(lock_path.read_text(encoding="utf-8"))
        self.assertIn("ENT-SAMPLE", repaired["entity_contracts"])
        self.assertIn(
            "SEM-DEMO-HELPER", repaired["semantic_component_sha256s"]
        )

    def test_kernelization_claim_rejects_stale_planning_attestation(
        self,
    ) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        manifest_path = (
            self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        )
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["canonical_name"] = "changed without adversarial re-attestation"
        manifest_path.write_bytes(canonical_bytes(manifest))
        digest = sha256_file(manifest_path)
        lock_path = self.root / ".proof-engine" / "data" / "lean-plan-lock.json"
        lock = json.loads(lock_path.read_text(encoding="utf-8"))
        relative = manifest_path.relative_to(self.root).as_posix()
        lock["manifests"][relative] = digest
        lock["entity_contracts"]["ENT-SAMPLE"]["manifest_sha256"] = digest
        lock_path.write_bytes(canonical_bytes(lock))

        coverage_row = lean_work_coverage(self.paths)["entities"][0]
        self.assertTrue(coverage_row["kernelization_structurally_ready"])
        self.assertFalse(coverage_row["kernelization_contract_ready"])
        self.assertFalse(coverage_row["claim_admission_ready"])
        self.assertFalse(coverage_row["claim_ready"])
        self.assertTrue(
            any(
                "atomicity attestation" in blocker
                for blocker in coverage_row["claim_admission_blockers"]
            ),
            coverage_row,
        )
        with self.assertRaisesRegex(
            ValidationError, "atomicity attestation"
        ):
            claim_lean_entity(
                self.paths,
                entity_id="ENT-SAMPLE",
                agent_id="kernel-worker",
                mode="kernelization",
            )

    def test_work_next_claims_but_preflight_rejects_planning_placeholder(self) -> None:
        manifest_path = (
            self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        )
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["build"]["command"] = ["false"]
        write_entity_manifest(manifest_path, manifest)
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])

        row = lean_work_coverage(self.paths)["entities"][0]
        self.assertTrue(row["claim_ready"])
        self.assertFalse(row["preflight_ready"])
        self.assertIn(
            "build contract still uses a planning placeholder command",
            row["preflight_admission_blockers"],
        )
        self.assertEqual(
            claim_lean_entity(
                self.paths,
                entity_id="ENT-SAMPLE",
                agent_id="kernel-worker",
                mode="kernelization",
            )["agent_id"],
            "kernel-worker",
        )

    def test_work_next_rejects_component_drift_seen_by_claim_admission(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        components_path = (
            self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
        )
        payload = json.loads(components_path.read_text(encoding="utf-8"))
        payload["components"][0]["roles"].append("carrier")
        payload["components"][0]["roles"].sort()
        components_path.write_bytes(canonical_bytes(payload))

        row = lean_work_coverage(self.paths)["entities"][0]
        self.assertFalse(row["claim_ready"])
        self.assertTrue(
            any(
                "semantic component differs from frozen claim contract" in blocker
                for blocker in row["claim_admission_blockers"]
            ),
            row,
        )
        with self.assertRaisesRegex(
            Exception, "semantic component differs from frozen claim contract"
        ):
            claim_lean_entity(
                self.paths,
                entity_id="ENT-SAMPLE",
                agent_id="kernel-worker",
                mode="kernelization",
            )

    def test_work_next_excludes_descendant_with_conflicting_context_owners(
        self,
    ) -> None:
        coverage = {
            "entities": [
                {
                    "entity_id": "PARENT-A",
                    "owner_continuity": {
                        "phase": "kernel-corridor-first-refusal",
                        "owner_agent_id": "worker-a",
                        "owned_subtree_entity_ids": ["CHILD"],
                    },
                    "owner_continuity_active": True,
                },
                {
                    "entity_id": "PARENT-B",
                    "owner_continuity": {
                        "phase": "reviewed-awaiting-dependencies",
                        "owner_agent_id": "worker-b",
                        "owned_subtree_entity_ids": ["CHILD"],
                    },
                    "owner_continuity_active": True,
                },
                {
                    "entity_id": "CHILD",
                    "owner_continuity": None,
                    "owner_continuity_active": False,
                },
            ]
        }
        for requester in ("worker-a", "worker-b", "worker-c"):
            self.assertIn(
                "CHILD",
                _context_owner_excluded_entity_ids(
                    coverage, requester_id=requester
                ),
            )

    def test_successful_focused_preflight_is_hash_cached_and_visible(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        claim = claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="kernel-worker",
            mode="kernelization",
        )
        report, _, focus_paths = entity_build_target(
            self.paths,
            "ENT-SAMPLE",
            claim_scope_snapshot=claim["scope_snapshot"],
        )
        self.assertFalse(report.errors, report.errors)
        record_lean_entity_preflight(
            self.paths,
            entity_id="ENT-SAMPLE",
            claim_scope_snapshot=claim["scope_snapshot"],
            focus_paths=focus_paths,
        )
        row = lean_work_coverage(self.paths)["entities"][0]
        self.assertTrue(row["kernelization_contract_ready"])
        self.assertFalse(row["claim_ready"])
        self.assertTrue(row["preflight_ready"])
        self.assertEqual(row["preflight_state"], "ready")
        release_lean_entity_claim(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="kernel-worker",
        )
        self.assertEqual(
            main(
                [
                    "--project",
                    str(self.root),
                    "lean",
                    "work",
                    "next",
                    "--preflight-ready",
                ]
            ),
            0,
        )

        entry_path = (
            self.root / "lean" / "ProofEngineGates" / "sample" / "Entry.lean"
        )
        entry_path.write_text(
            entry_path.read_text(encoding="utf-8") + "\n-- concurrent source drift\n",
            encoding="utf-8",
        )
        stale = lean_work_coverage(self.paths)["entities"][0]
        self.assertFalse(stale["preflight_ready"])
        self.assertEqual(stale["preflight_state"], "required")

    def test_kernelization_claim_rejects_mismatched_self_output_declaration(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        components_path = (
            self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
        )
        payload = json.loads(components_path.read_text(encoding="utf-8"))
        payload["components"][0] = {
            "id": "SEM-DEMO-HELPER",
            "evidence_kind": "gate-output-definition",
            "producer_entity_id": "ENT-SAMPLE",
            "planned_declaration": "Demo.someDifferentOutput",
            "reference_id": "REF-SAMPLE",
            "definition": "The exact canonical sample proposition produced by this gate.",
            "roles": ["normalization", "object", "scope"],
        }
        components_path.write_bytes(canonical_bytes(payload))
        row_hash = sha256_bytes(canonical_bytes(payload["components"][0]))
        lock_path = self.root / ".proof-engine" / "data" / "lean-plan-lock.json"
        lock = json.loads(lock_path.read_text(encoding="utf-8"))
        lock["semantic_component_sha256s"]["SEM-DEMO-HELPER"] = row_hash
        lock["semantic_components_sha256"] = sha256_file(components_path)
        lock_path.write_bytes(canonical_bytes(lock))

        with self.assertRaisesRegex(
            Exception, "self-produced semantic output is not the exact close output"
        ):
            claim_lean_entity(
                self.paths,
                entity_id="ENT-SAMPLE",
                agent_id="kernel-worker",
                mode="kernelization",
            )

    def test_declared_self_semantic_definition_is_an_allowed_recipe_output(self) -> None:
        self.assertTrue(
            _self_produced_output_is_declared(
                component_id="SEM-DEMO-HELPER",
                planned_declaration="Demo.sampleSemanticOutput",
                close_declaration="Demo.closeSampleProof",
                recipe_outputs={"SEM-DEMO-HELPER"},
                semantic_declarations={"Demo.sampleSemanticOutput"},
            )
        )
        self.assertFalse(
            _self_produced_output_is_declared(
                component_id="SEM-DEMO-HELPER",
                planned_declaration="Demo.unlistedOutput",
                close_declaration="Demo.closeSampleProof",
                recipe_outputs={"SEM-DEMO-HELPER"},
                semantic_declarations={"Demo.sampleSemanticOutput"},
            )
        )

    def test_decomposition_claim_allows_contained_dag_growth_and_parent_transition(
        self,
    ) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        sample_path = (
            self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        )
        sample = json.loads(sample_path.read_text(encoding="utf-8"))

        def make_child(entity_id: str, folder: str) -> None:
            child = json.loads(json.dumps(sample))
            child["entity_id"] = entity_id
            child["canonical_name"] = f"contained decomposition child {entity_id}"
            child_path = (
                self.root
                / "lean"
                / "ProofEngineGates"
                / folder
                / "gate.json"
            )
            child_path.parent.mkdir(parents=True)
            write_entity_manifest(child_path, child)

        make_child("ENT-SAMPLE-DECOMP-CHILD-ONE", "sample-decomp-child-one")
        sample["gate_kind"] = "expansion"
        sample["dependencies"] = [
            {
                "entity_id": "ENT-SAMPLE-DECOMP-CHILD-ONE",
                "role": "the first exact child exposed by recursive decomposition",
                "reference_id": "REF-SAMPLE",
            }
        ]
        sample["assembly_basis"] = []
        sample["proof_contract"]["decomposition_complete"] = False
        sample["proof_contract"].pop("recipe")
        sample["expansion_contract"] = {
            "completion_rule": "Continue until the exact child DAG is complete.",
            "unresolved_actions": [
                {
                    "id": "EXPAND-CHILDREN",
                    "question": "Expose every exact semantic child.",
                    "reference_id": "REF-SAMPLE",
                    "expected_children": "the recursively declared child DAG",
                    "completion_evidence": "complete child manifests and workcards",
                }
            ],
        }
        write_entity_manifest(sample_path, sample)

        row = claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="decomposition-owner",
            mode="decomposition",
            decomposition_entity_prefixes=["ENT-SAMPLE-DECOMP-"],
            decomposition_folder_prefixes=[
                "lean/ProofEngineGates/sample-decomp-"
            ],
        )
        self.assertEqual(row["mode"], "decomposition")
        self.assertEqual(
            row["scope_snapshot"]["observed_descendant_entity_ids"],
            ["ENT-SAMPLE", "ENT-SAMPLE-DECOMP-CHILD-ONE"],
        )
        heartbeat_lean_entity_claim(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="decomposition-owner",
        )
        coverage = lean_work_coverage(self.paths)
        coverage_index = {
            item["entity_id"]: item for item in coverage["entities"]
        }
        self.assertEqual(
            coverage_index["ENT-SAMPLE"]["coverage_state"], "direct-claimed"
        )
        self.assertEqual(
            coverage_index["ENT-SAMPLE-DECOMP-CHILD-ONE"]["coverage_state"],
            "decomposition-covered",
        )

        self.assertEqual(
            main(
                [
                    "--project",
                    str(self.root),
                    "lean",
                    "plan",
                    "upgrade-claims",
                    "--entity",
                    "ENT-SAMPLE-DECOMP-CHILD-ONE",
                ]
            ),
            0,
        )
        lock = json.loads(
            (
                self.root / ".proof-engine" / "data" / "lean-plan-lock.json"
            ).read_text(encoding="utf-8")
        )
        self.assertIn("ENT-SAMPLE-DECOMP-CHILD-ONE", lock["entity_contracts"])
        with self.assertRaisesRegex(Exception, "covered by active decomposition"):
            claim_lean_entity(
                self.paths,
                entity_id="ENT-SAMPLE-DECOMP-CHILD-ONE",
                agent_id="competing-owner",
                mode="kernelization",
            )

        make_child("ENT-SAMPLE-DECOMP-CHILD-TWO", "sample-decomp-child-two")
        sample["gate_kind"] = "composite"
        sample["dependencies"].append(
            {
                "entity_id": "ENT-SAMPLE-DECOMP-CHILD-TWO",
                "role": "the final exact child exposed when decomposition completes",
                "reference_id": "REF-SAMPLE",
            }
        )
        sample["dependencies"] = sorted(
            sample["dependencies"], key=lambda item: item["entity_id"]
        )
        sample["proof_contract"]["decomposition_complete"] = True
        sample["proof_contract"]["recipe"] = [
            {
                "id": "ASSEMBLE-CHILDREN",
                "operation": "assemble the two exact child outputs",
                "operation_kind": "finite-assembly",
                "uses": [
                    "dependency:ENT-SAMPLE-DECOMP-CHILD-ONE",
                    "dependency:ENT-SAMPLE-DECOMP-CHILD-TWO",
                ],
                "bindings": [],
                "transformation": "apply the frozen exact assembly recipe",
                "output": "the original sample gate",
                "output_type": "Demo.SampleGate",
                "output_component_ids": ["SEM-DEMO-HELPER"],
                "semantic_transports": [],
                "side_conditions": [],
                "reference_id": "REF-SAMPLE",
                "produces": "Demo.closeSampleProof",
            }
        ]
        sample.pop("expansion_contract")
        write_entity_manifest(sample_path, sample)
        renewed = heartbeat_lean_entity_claim(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="decomposition-owner",
        )
        self.assertEqual(renewed["mode"], "decomposition")
        self.assertEqual(
            renewed["scope_snapshot"]["observed_descendant_entity_ids"],
            [
                "ENT-SAMPLE",
                "ENT-SAMPLE-DECOMP-CHILD-ONE",
                "ENT-SAMPLE-DECOMP-CHILD-TWO",
            ],
        )
        coverage = lean_work_coverage(self.paths)
        coverage_index = {
            item["entity_id"]: item for item in coverage["entities"]
        }
        self.assertEqual(
            coverage_index["ENT-SAMPLE-DECOMP-CHILD-TWO"]["coverage_state"],
            "decomposition-covered",
        )

        rogue = json.loads(json.dumps(sample["dependencies"][0]))
        rogue["entity_id"] = "ENT-ROGUE-CHILD"
        sample["dependencies"].append(rogue)
        sample["dependencies"] = sorted(
            sample["dependencies"], key=lambda item: item["entity_id"]
        )
        make_child("ENT-ROGUE-CHILD", "rogue-child")
        write_entity_manifest(sample_path, sample)
        with self.assertRaisesRegex(Exception, "escapes entity prefixes"):
            heartbeat_lean_entity_claim(
                self.paths,
                entity_id="ENT-SAMPLE",
                agent_id="decomposition-owner",
            )

    def test_review_discovered_contract_error_requires_correction_claim_and_review(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        flagged = flag_lean_contract_error(
            self.paths,
            entity_id="ENT-SAMPLE",
            error_id="RCE-SAMPLE-WRAPPER",
            finding="The local close is only a verbatim alias of existing producer evidence.",
            required_correction=(
                "Reclassify the node as existing-producer evidence and remove the wrapper."
            ),
            evidence=["Demo.closeSampleProof aliases Demo.helper"],
            reviewer_id="adversarial-reviewer",
        )
        self.assertEqual(flagged["status"], "active")
        entity = scan_lean_graph(self.paths).payload["semantic_entities"][0]
        self.assertEqual(entity["state"], "needs-correction")
        self.assertEqual(entity["lifecycle_phase"], "needs-correction")
        self.assertFalse(entity["actionable"])
        with self.assertRaisesRegex(Exception, "requires a correction claim"):
            claim_lean_entity(
                self.paths,
                entity_id="ENT-SAMPLE",
                agent_id="kernel-worker",
                mode="kernelization",
            )
        correction = claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="correction-owner",
            mode="correction",
        )
        self.assertEqual(correction["mode"], "correction")
        self.assertEqual(list_lean_contract_errors(self.paths)[0]["owner"], "correction-owner")

        manifest_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["proof_contract"]["paper_route"] += " Corrected classification."
        write_entity_manifest(manifest_path, manifest)
        review_path = self.root / "review" / "RCE-SAMPLE-WRAPPER.md"
        write(
            review_path,
            "Independent reviewer independent-reviewer confirms that the corrected "
            "contract matches the cited source, "
            "preserves the exact target and dependency interface, removes the false "
            "classification, and introduces no new mathematical assumption, carrier, "
            "normalization, or hidden proof obligation.\n",
        )
        resolved = resolve_lean_contract_error(
            self.paths,
            entity_id="ENT-SAMPLE",
            error_id="RCE-SAMPLE-WRAPPER",
            agent_id="correction-owner",
            reviewer_id="independent-reviewer",
            resolution="corrected-contract",
            review_evidence_path="review/RCE-SAMPLE-WRAPPER.md",
        )
        self.assertEqual(resolved["status"], "resolved")
        status = json.loads(
            (self.root / ".proof-engine" / "data" / "lean-entity-status.json").read_text(
                encoding="utf-8"
            )
        )
        self.assertEqual(status["entities"]["ENT-SAMPLE"]["state"], "open")

    def test_review_scope_seals_dependency_contract_without_requiring_its_components(self) -> None:
        target_component = "SEM-TARGET"
        missing_dependency_component = "SEM-OPEN-DEPENDENCY"
        lock = {
            "entity_contracts": {
                "ENT-TARGET": {
                    "entity_id": "ENT-TARGET",
                    "depends_on": ["ENT-OPEN-DEPENDENCY"],
                    "semantic_component_closure_ids": [target_component],
                },
                "ENT-OPEN-DEPENDENCY": {
                    "entity_id": "ENT-OPEN-DEPENDENCY",
                    "depends_on": [],
                    "semantic_component_closure_ids": [
                        missing_dependency_component
                    ],
                },
            },
            "semantic_component_sha256s": {target_component: "a" * 64},
            "plan_sha256": "b" * 64,
            "frozen_at": "2026-08-10T00:00:00+00:00",
        }

        review_scope = _claim_scope_contract(
            lock,
            entity_id="ENT-TARGET",
            action_id=None,
            mode="review",
        )

        self.assertEqual(
            review_scope["semantic_component_sha256s"],
            {target_component: "a" * 64},
        )
        self.assertEqual(review_scope["dependency_contracts"], {})
        self.assertEqual(review_scope["closure_entity_ids"], ["ENT-TARGET"])
        self.assertEqual(
            review_scope["target_contract"]["depends_on"],
            ["ENT-OPEN-DEPENDENCY"],
        )
        with self.assertRaisesRegex(
            ValidationError, missing_dependency_component
        ):
            _claim_scope_contract(
                lock,
                entity_id="ENT-TARGET",
                action_id=None,
                mode="kernelization",
            )

    def test_owner_continuation_hides_own_awaiting_independent_review(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        config = _load_config(self.paths)
        atomic_write(
            config.entity_status_path,
            canonical_bytes(
                {
                    "schema_version": 1,
                    "entities": {
                        "ENT-SAMPLE": {
                            "state": "needs-correction",
                            "owner_continuity": {
                                "owner_agent_id": "corrector",
                                "phase": "reviewed-awaiting-dependencies",
                                "expires_at": "2099-01-01T00:00:00+00:00",
                                "owned_subtree_entity_ids": [],
                            },
                        }
                    },
                }
            ),
        )
        focused = {
            "entities": [
                {
                    "entity_id": "ENT-SAMPLE",
                    "coverage_state": "unclaimed",
                    "state": "needs-correction",
                    "gate_kind": "atomic",
                    "root_reachable": True,
                    "frozen_manifest_current": True,
                    "blocked_by": [],
                    "review_ready": True,
                    "claim_ready": False,
                    "correction_review_handoff_state": (
                        "awaiting-independent-review"
                    ),
                    "correction_review_handoff_corrected_by": "corrector",
                }
            ]
        }
        with patch(
            "proof_engine.lean_graph._focused_claim_coverage_unlocked",
            return_value=focused,
        ):
            self.assertEqual(
                lean_owner_continuation_frontier(
                    self.paths, agent_id="corrector"
                ),
                [],
            )

    def test_contract_error_rejects_unchanged_manifest_and_component_rows(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        flag_lean_contract_error(
            self.paths,
            entity_id="ENT-SAMPLE",
            error_id="RCE-SAMPLE-NO-CHANGE",
            finding="The reviewed semantic registration requires correction.",
            required_correction="Correct the selected component binding.",
            evidence=["Focused admission found a selected component mismatch."],
            reviewer_id="adversarial-reviewer",
        )
        claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="correction-owner",
            mode="correction",
        )
        review_path = self.root / "review" / "RCE-SAMPLE-NO-CHANGE.md"
        write(review_path, "Independent review found no correction.\n")
        with self.assertRaisesRegex(
            Exception, "manifest and selected semantic components did not change"
        ):
            resolve_lean_contract_error(
                self.paths,
                entity_id="ENT-SAMPLE",
                error_id="RCE-SAMPLE-NO-CHANGE",
                agent_id="correction-owner",
                reviewer_id="independent-reviewer",
                resolution="corrected-contract",
                review_evidence_path="review/RCE-SAMPLE-NO-CHANGE.md",
            )

    def test_contract_error_accepts_scoped_semantic_registry_correction(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        flagged = flag_lean_contract_error(
            self.paths,
            entity_id="ENT-SAMPLE",
            error_id="RCE-SAMPLE-COMPONENT",
            finding="The selected semantic component registration is stale.",
            required_correction="Correct only the selected component row.",
            evidence=["Focused admission found a selected registry mismatch."],
            reviewer_id="adversarial-reviewer",
        )
        claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="correction-owner",
            mode="correction",
        )
        config = _load_config(self.paths)
        registry = load_json_stable(config.semantic_components_path)
        component = next(
            row for row in registry["components"] if row["id"] == "SEM-DEMO-HELPER"
        )
        component["roles"] = sorted(set(component["roles"] + ["target"]))
        atomic_write(config.semantic_components_path, canonical_bytes(registry))
        review_path = self.root / "review" / "RCE-SAMPLE-COMPONENT.md"
        write(
            review_path,
            "Independent reviewer independent-reviewer confirms that the scoped "
            "SEM-DEMO-HELPER role repair is limited to the selected component row, "
            "matches the pinned sample proposition, preserves every unrelated registry "
            "entry, and introduces no broader semantic or dependency claim.\n",
        )
        resolved = resolve_lean_contract_error(
            self.paths,
            entity_id="ENT-SAMPLE",
            error_id="RCE-SAMPLE-COMPONENT",
            agent_id="correction-owner",
            reviewer_id="independent-reviewer",
            resolution="corrected-contract",
            review_evidence_path="review/RCE-SAMPLE-COMPONENT.md",
        )
        self.assertEqual(resolved["status"], "resolved")
        self.assertNotEqual(
            resolved["resolved_semantic_component_snapshot"],
            flagged["semantic_component_snapshot"],
        )

    def test_correction_heartbeat_rebases_ambient_plan_and_repairs_generated_status(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        flagged = flag_lean_contract_error(
            self.paths,
            entity_id="ENT-SAMPLE",
            error_id="RCE-SAMPLE-AMBIENT",
            finding="The reviewed semantic contract requires correction.",
            required_correction="Correct the claimed gate without changing ownership.",
            evidence=["Independent review found a contract mismatch."],
            reviewer_id="adversarial-reviewer",
        )
        claimed = claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="correction-owner",
            mode="correction",
        )
        old_plan = claimed["scope_snapshot"]["plan_sha256"]

        lock_path = self.root / ".proof-engine" / "data" / "lean-plan-lock.json"
        lock = json.loads(lock_path.read_text(encoding="utf-8"))
        lock["plan_sha256"] = "f" * 64
        lock["frozen_at"] = "2099-01-01T00:00:00+00:00"
        atomic_write(lock_path, canonical_bytes(lock))
        status_path = self.root / ".proof-engine" / "data" / "lean-entity-status.json"
        atomic_write(
            status_path,
            canonical_bytes(
                {"schema_version": 1, "entities": {"ENT-SAMPLE": {"state": "open"}}}
            ),
        )

        drift = inspect_lean_claim_drift(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="correction-owner",
        )
        self.assertEqual(drift["true_drift"], [])
        self.assertTrue(drift["compatible_refreeze"])
        with patch(
            "proof_engine.lean_graph._lean_work_coverage_unlocked",
            side_effect=AssertionError("heartbeat must not rebuild global coverage"),
        ):
            renewed = heartbeat_lean_entity_claim(
                self.paths,
                entity_id="ENT-SAMPLE",
                agent_id="correction-owner",
            )
        self.assertNotEqual(renewed["scope_snapshot"]["plan_sha256"], old_plan)
        self.assertEqual(renewed["ambient_rebase_count"], 1)
        self.assertTrue(renewed["coverage_refresh_deferred"])
        repaired_status = json.loads(status_path.read_text(encoding="utf-8"))
        self.assertEqual(
            repaired_status["entities"]["ENT-SAMPLE"],
            {
                "state": "needs-correction",
                "contract_error_id": flagged["error_id"],
                "contract_error_fingerprint": flagged["fingerprint"],
            },
        )

    def test_scoped_and_full_refreeze_preserve_correction_claim_identity(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        flagged = flag_lean_contract_error(
            self.paths,
            entity_id="ENT-SAMPLE",
            error_id="RCE-SAMPLE-REFREEZE",
            finding="The reviewed semantic contract requires correction.",
            required_correction="Correct the claimed gate without changing ownership.",
            evidence=["Independent review found a contract mismatch."],
            reviewer_id="adversarial-reviewer",
        )
        claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="correction-owner",
            mode="correction",
        )

        upgrade_legacy_lean_plan_for_claims(self.paths, ["ENT-SAMPLE"])
        claims_path = self.root / ".proof-engine" / "data" / "lean-entity-claims.json"
        scoped_claim = json.loads(claims_path.read_text(encoding="utf-8"))["claims"][
            "ENT-SAMPLE"
        ]
        self.assertEqual(scoped_claim["mode"], "correction")
        self.assertEqual(
            scoped_claim["scope_snapshot"]["contract_error_id"],
            flagged["error_id"],
        )
        self.assertEqual(
            scoped_claim["scope_snapshot"]["contract_error_fingerprint"],
            flagged["fingerprint"],
        )

        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        full_claim = json.loads(claims_path.read_text(encoding="utf-8"))["claims"][
            "ENT-SAMPLE"
        ]
        self.assertEqual(full_claim["mode"], "correction")
        self.assertEqual(
            full_claim["scope_snapshot"]["contract_error_id"],
            flagged["error_id"],
        )
        self.assertEqual(
            full_claim["scope_snapshot"]["contract_error_fingerprint"],
            flagged["fingerprint"],
        )

    def test_scoped_upgrade_prunes_expired_claim_records(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="expired-owner",
            mode="kernelization",
        )
        claims_path = self.root / ".proof-engine" / "data" / "lean-entity-claims.json"
        claims = json.loads(claims_path.read_text(encoding="utf-8"))
        claims["claims"]["ENT-SAMPLE"]["expires_at"] = "2000-01-01T00:00:00+00:00"
        atomic_write(claims_path, canonical_bytes(claims))
        upgrade_legacy_lean_plan_for_claims(self.paths, ["ENT-SAMPLE"])
        upgraded = json.loads(claims_path.read_text(encoding="utf-8"))
        self.assertEqual(upgraded["claims"], {})

    def test_unowned_root_correction_does_not_mutex_independent_claims(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        coverage = lean_work_coverage(self.paths)
        coverage["unclaimed_root_needs_correction_entity_ids"] = [
            "ENT-URGENT-CORRECTION"
        ]
        coverage["summary"]["unclaimed_root_needs_correction_entity_count"] = 1
        with patch(
            "proof_engine.lean_graph._lean_work_coverage_unlocked",
            return_value=coverage,
        ):
            claimed = claim_lean_entity(
                self.paths,
                entity_id="ENT-SAMPLE",
                agent_id="new-kernel-worker",
                mode="kernelization",
            )
        self.assertTrue(claimed["coverage_refresh_deferred"])

        coverage["unclaimed_root_needs_correction_entity_ids"] = []
        coverage["summary"]["unclaimed_root_needs_correction_entity_count"] = 0
        with patch(
            "proof_engine.lean_graph._lean_work_coverage_unlocked",
            return_value=coverage,
        ):
            renewed_without_backlog = claim_lean_entity(
                self.paths,
                entity_id="ENT-SAMPLE",
                agent_id="new-kernel-worker",
                mode="kernelization",
            )
        self.assertEqual(renewed_without_backlog["started_at"], claimed["started_at"])

        coverage["unclaimed_root_needs_correction_entity_ids"] = [
            "ENT-URGENT-CORRECTION"
        ]
        coverage["summary"]["unclaimed_root_needs_correction_entity_count"] = 1
        with patch(
            "proof_engine.lean_graph._lean_work_coverage_unlocked",
            return_value=coverage,
        ):
            renewed = claim_lean_entity(
                self.paths,
                entity_id="ENT-SAMPLE",
                agent_id="new-kernel-worker",
                mode="kernelization",
            )
        self.assertEqual(renewed["started_at"], claimed["started_at"])

    def test_existing_producer_leaf_binds_original_theorem_without_wrapper(self) -> None:
        producer_path = self.root / "lean" / "Demo" / "A.lean"
        write(
            producer_path,
            "namespace Demo\ndef helper : Prop := True\n"
            "theorem existingProducer : helper := by trivial\nend Demo\n",
        )
        producer_text = producer_path.read_text(encoding="utf-8")
        producer = next(
            row
            for row in _declarations(
                "Demo.A",
                "lean/Demo/A.lean",
                producer_text,
                re.compile(r"(?:Gate|Input|Output)$"),
            )
            if row.name == "Demo.existingProducer"
        )
        check_id = "CHECK-DEMO-EXISTING-PRODUCER"
        write(
            self.root / "lean" / "lakefile.toml",
            'name = "SyntheticExistingProducerFixture"\nbuildDir = "b"\n',
        )
        artifact_paths = lean_module_artifact_paths(self.root / "lean", "Demo.A")
        assert artifact_paths is not None
        canonical_olean, _ = artifact_paths
        canonical_olean.parent.mkdir(parents=True, exist_ok=True)
        canonical_olean.write_bytes(b"synthetic-existing-producer-olean")
        self.paths.checks.write_bytes(
            canonical_bytes(
                {
                    "schema_version": 1,
                    "checks": [
                        {
                            "id": check_id,
                            "kind": "formalization",
                            "command": [
                                sys.executable,
                                "-c",
                                (
                                    "memory_cap = '-M16384'; "
                                    "raise RuntimeError('existing-producer command must not run')"
                                ),
                            ],
                            "cwd": ".",
                            "timeout_seconds": 30,
                            "required_exit_code": 0,
                            "required_stdout_regex": None,
                            "memory_mib": 16384,
                            "assumptions": [],
                            "inputs": [
                                {
                                    "path": "lean/Demo/A.lean",
                                    "sha256": sha256_file(producer_path),
                                    "forbidden_tokens": ["sorry", "admit", "axiom"],
                                },
                                {
                                    "path": canonical_olean.relative_to(self.root).as_posix(),
                                    "sha256": sha256_file(canonical_olean),
                                },
                            ],
                        }
                    ],
                }
            )
        )
        manifest = {
            "schema_version": 3,
            "entity_id": "ENT-EXISTING-PRODUCER",
            "canonical_name": "existing sample producer",
            "gate_kind": "existing-producer",
            "semantic_reference_id": "REF-SAMPLE",
            "mathematical_definition": {
                "statement": "The already proved root-reachable sample theorem is available.",
                "variables": "No additional variables or proof premises.",
                "semantic_profile": {
                    "object": "the canonical sample proposition",
                    "scope": "the existing root-reachable theorem Demo.existingProducer",
                    "normalization": "the exact proposition Demo.helper",
                    "component_ids": {
                        "object": ["SEM-DEMO-HELPER"],
                        "scope": ["SEM-DEMO-HELPER"],
                        "normalization": ["SEM-DEMO-HELPER"],
                    },
                },
            },
            "lean_contract": {
                "existing_producer_declaration": "Demo.existingProducer"
            },
            "existing_producer": {
                "declaration": "Demo.existingProducer",
                "declaration_sha256": sha256_bytes(producer.text.encode("utf-8")),
                "check_id": check_id,
            },
            "dependencies": [],
            "assembly_basis": [],
            "proof_contract": {
                "paper_route": "Register the exact already proved theorem as sealed evidence.",
                "acceptance": "No local Lean wrapper exists; the original theorem is replayed.",
                "decomposition_complete": True,
                "recipe": [],
                "max_local_declarations": 0,
                "max_source_lines": 0,
            },
            "build": {
                "cwd": ".",
                "command": [sys.executable, "-c", "raise SystemExit(0)"],
                "timeout_seconds": 30,
            },
        }
        path = (
            self.root
            / "lean"
            / "ProofEngineGates"
            / "existing-producer"
            / "gate.json"
        )
        path.parent.mkdir(parents=True)
        write_entity_manifest(path, manifest)
        sample_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        sample = json.loads(sample_path.read_text(encoding="utf-8"))
        helper = next(
            row
            for row in _declarations(
                "Demo.A",
                "lean/Demo/A.lean",
                producer_text,
                re.compile(r"(?:Gate|Input|Output)$"),
            )
            if row.name == "Demo.helper"
        )
        sample["assembly_basis"][0]["declaration_sha256"] = sha256_bytes(
            helper.text.encode("utf-8")
        )
        component_path = (
            self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
        )
        component_payload = json.loads(component_path.read_text(encoding="utf-8"))
        component_payload["components"][0]["declaration_sha256"] = sha256_bytes(
            helper.text.encode("utf-8")
        )
        component_path.write_bytes(canonical_bytes(component_payload))
        sample["gate_kind"] = "composite"
        sample["dependencies"] = [
            {
                "entity_id": "ENT-EXISTING-PRODUCER",
                "role": "supplies the exact already proved sample proposition",
                "reference_id": "REF-SAMPLE",
            }
        ]
        sample["proof_contract"]["recipe"][0]["uses"] = [
            "basis:Demo.helper",
            "entity:ENT-EXISTING-PRODUCER",
        ]
        sample["proof_contract"]["recipe"][0]["bindings"].append(
            {
                "source": "entity:ENT-EXISTING-PRODUCER",
                "role": "the original premise-free producer theorem",
                "instantiation": "use Demo.existingProducer without parameters",
            }
        )
        sample["proof_contract"]["recipe"][0]["bindings"] = sorted(
            sample["proof_contract"]["recipe"][0]["bindings"],
            key=lambda row: row["source"],
        )
        write_entity_manifest(sample_path, sample)
        write(
            self.root / "lean" / "ProofEngineGates" / "sample" / "Entry.lean",
            "import Demo.A\nnamespace Demo\ndef SampleGate : Prop := helper\n"
            "theorem closeSampleProof : SampleGate := by exact existingProducer\nend Demo\n",
        )
        report = freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        self.assertFalse(report.errors, report.errors)
        entity = next(
            row
            for row in report.payload["semantic_entities"]
            if row["entity_id"] == "ENT-EXISTING-PRODUCER"
        )
        self.assertEqual(entity["gate_kind"], "existing-producer")
        self.assertTrue(entity["materialized"])
        self.assertTrue(entity["execution_ready"])
        self.assertEqual(entity["modules"], [])
        self.assertFalse(any(path.parent.glob("*.lean")))
        claim_lean_entity(
            self.paths,
            entity_id="ENT-EXISTING-PRODUCER",
            agent_id="existing-producer-reviewer",
            mode="kernelization",
        )
        build_report, build_entity, focus_paths = entity_build_target(
            self.paths, "ENT-EXISTING-PRODUCER"
        )
        self.assertFalse(build_report.errors, build_report.errors)
        self.assertEqual(
            build_entity["existing_producer"]["declaration"],
            "Demo.existingProducer",
        )
        self.assertEqual(focus_paths, set())
        with patch(
            "proof_engine.lean_graph.run_registered_check",
            side_effect=AssertionError("existing-producer command was executed"),
        ) as check_runner:
            promoted = promote_lean_entity_kernel_only(
                self.paths,
                "ENT-EXISTING-PRODUCER",
                check_id,
                "existing-producer-reviewer",
            )
        check_runner.assert_not_called()
        promoted_entity = next(
            row
            for row in promoted.payload["semantic_entities"]
            if row["entity_id"] == "ENT-EXISTING-PRODUCER"
        )
        self.assertEqual(promoted_entity["state"], "kernel-only")
        status = json.loads(
            (self.root / ".proof-engine" / "data" / "lean-entity-status.json")
            .read_text(encoding="utf-8")
        )["entities"]["ENT-EXISTING-PRODUCER"]
        self.assertTrue(status["git_milestone"]["created_commit"])
        committed = subprocess.run(
            [
                "git",
                "show",
                "--format=",
                "--name-only",
                status["git_milestone"]["commit"],
            ],
            cwd=self.root,
            check=True,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
        ).stdout.splitlines()
        self.assertIn(
            "lean/ProofEngineGates/existing-producer/kernel-receipt.json",
            committed,
        )

    def test_legacy_plan_claim_upgrade_ignores_unrelated_inflight_generation(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="agent-one",
            mode="kernelization",
            lease_minutes=30,
        )
        lock_path = self.root / ".proof-engine" / "data" / "lean-plan-lock.json"
        lock = json.loads(lock_path.read_text(encoding="utf-8"))
        lock.pop("entity_contracts")
        lock.pop("semantic_component_sha256s")
        lock_path.write_bytes(canonical_bytes(lock))
        claims_path = self.root / ".proof-engine" / "data" / "lean-entity-claims.json"
        claims = json.loads(claims_path.read_text(encoding="utf-8"))
        for row in claims["claims"].values():
            row.pop("scope_snapshot", None)
        claims_path.write_bytes(canonical_bytes(claims))

        # An in-flight sibling manifest is intentionally malformed.  Migrating
        # the already frozen generation must not scan or bless that sibling.
        write(
            self.root / "lean" / "ProofEngineGates" / "inflight" / "gate.json",
            "{ not-yet-valid-json",
        )
        with patch(
            "proof_engine.cli.scan_lean_graph",
            side_effect=AssertionError("legacy claim migration attempted a global scan"),
        ):
            self.assertEqual(
                main(
                    [
                        "--project",
                        str(self.root),
                        "lean",
                        "plan",
                        "upgrade-claims",
                    ]
                ),
                0,
            )
        upgraded = json.loads(lock_path.read_text(encoding="utf-8"))
        self.assertTrue(upgraded["claim_compatibility_generation"])
        self.assertFalse(upgraded["full_plan_validated"])
        self.assertIn("ENT-SAMPLE", upgraded["entity_contracts"])
        self.assertEqual(
            main(
                [
                    "--project",
                    str(self.root),
                    "lean",
                    "work",
                    "heartbeat",
                    "--entity",
                    "ENT-SAMPLE",
                    "--agent-id",
                    "agent-one",
                ]
            ),
            0,
        )

    def test_legacy_plan_claim_upgrade_isolates_one_blocked_scope(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="agent-one",
            mode="kernelization",
            lease_minutes=30,
        )
        lock_path = self.root / ".proof-engine" / "data" / "lean-plan-lock.json"
        lock = json.loads(lock_path.read_text(encoding="utf-8"))
        lock.pop("entity_contracts")
        lock.pop("semantic_component_sha256s")
        lock_path.write_bytes(canonical_bytes(lock))
        claims_path = self.root / ".proof-engine" / "data" / "lean-entity-claims.json"
        claims = json.loads(claims_path.read_text(encoding="utf-8"))
        for row in claims["claims"].values():
            row.pop("scope_snapshot", None)
        claims_path.write_bytes(canonical_bytes(claims))
        self.assertEqual(
            main(
                [
                    "--project",
                    str(self.root),
                    "lean",
                    "plan",
                    "upgrade-claims",
                ]
            ),
            0,
        )

        # Simulate a second legacy claim whose live manifest is independently
        # blocked by one missing semantic component.  The valid first scope
        # must remain claimable rather than being rolled back with its sibling.
        lock = json.loads(lock_path.read_text(encoding="utf-8"))
        lock["compatibility_legacy_entity_ids"].append("ENT-BLOCKED")
        lock_path.write_bytes(canonical_bytes(lock))
        sample_manifest_path = (
            self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        )
        blocked_manifest = json.loads(sample_manifest_path.read_text(encoding="utf-8"))
        blocked_manifest["entity_id"] = "ENT-BLOCKED"
        blocked_manifest["mathematical_definition"]["semantic_profile"][
            "component_ids"
        ]["scope"] = "SEM-MISSING-AMBIENT"
        blocked_manifest_path = (
            self.root / "lean" / "ProofEngineGates" / "blocked" / "gate.json"
        )
        blocked_manifest_path.parent.mkdir(parents=True, exist_ok=True)
        write_entity_manifest(blocked_manifest_path, blocked_manifest)
        claims = json.loads(claims_path.read_text(encoding="utf-8"))
        blocked_claim = dict(claims["claims"]["ENT-SAMPLE"])
        blocked_claim["entity_id"] = "ENT-BLOCKED"
        blocked_claim["agent_id"] = "agent-blocked"
        blocked_claim.pop("scope_snapshot", None)
        claims["claims"]["ENT-BLOCKED"] = blocked_claim
        claims_path.write_bytes(canonical_bytes(claims))

        result = main(
            [
                "--project",
                str(self.root),
                "lean",
                "plan",
                "upgrade-claims",
            ]
        )
        self.assertEqual(result, 0)
        upgraded = json.loads(lock_path.read_text(encoding="utf-8"))
        self.assertIn("ENT-SAMPLE", upgraded["entity_contracts"])
        self.assertNotIn("ENT-BLOCKED", upgraded["entity_contracts"])
        self.assertIn("ENT-BLOCKED", upgraded["claim_scope_blockers"])
        preserved = json.loads(claims_path.read_text(encoding="utf-8"))["claims"][
            "ENT-BLOCKED"
        ]
        self.assertIn("SEM-MISSING-AMBIENT", preserved["scope_migration_blocker"])
        self.assertNotIn("scope_snapshot", preserved)
        self.assertEqual(
            main(
                [
                    "--project",
                    str(self.root),
                    "lean",
                    "plan",
                    "upgrade-claims",
                    "--entity",
                    "ENT-BLOCKED",
                ]
            ),
            2,
        )

    def test_scoped_upgrade_preserves_unadopted_ambient_claim(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        lock_path = self.root / ".proof-engine" / "data" / "lean-plan-lock.json"
        claims_path = self.root / ".proof-engine" / "data" / "lean-entity-claims.json"

        sample_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        ambient = json.loads(sample_path.read_text(encoding="utf-8"))
        ambient["entity_id"] = "ENT-AMBIENT-NEW"
        ambient["canonical_name"] = "ambient independently claimed gate"
        ambient_path = (
            self.root
            / "lean"
            / "ProofEngineGates"
            / "ambient-new"
            / "gate.json"
        )
        ambient_path.parent.mkdir(parents=True)
        write_entity_manifest(ambient_path, ambient)

        claims_path.write_bytes(
            canonical_bytes(
                {
                    "schema_version": 1,
                    "claims": {
                        "ENT-AMBIENT-NEW": {
                            "entity_id": "ENT-AMBIENT-NEW",
                            "action_id": None,
                            "agent_id": "ambient-agent",
                            "mode": "kernelization",
                            "started_at": "2099-01-01T00:00:00+00:00",
                            "heartbeat_at": "2099-01-01T00:00:00+00:00",
                            "expires_at": "2099-01-01T01:00:00+00:00",
                        }
                    },
                }
            )
        )

        upgraded = upgrade_legacy_lean_plan_for_claims(
            self.paths, ["ENT-SAMPLE"]
        )
        self.assertIn("ENT-SAMPLE", upgraded["entity_contracts"])
        self.assertNotIn("ENT-AMBIENT-NEW", upgraded["entity_contracts"])
        live_claims = json.loads(claims_path.read_text(encoding="utf-8"))["claims"]
        self.assertEqual(
            live_claims["ENT-AMBIENT-NEW"]["agent_id"], "ambient-agent"
        )
        self.assertEqual(
            json.loads(lock_path.read_text(encoding="utf-8"))["frozen_at"],
            upgraded["frozen_at"],
        )

    def test_scoped_upgrade_refreshes_previously_admitted_off_root_contract(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        sample_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        admitted = json.loads(sample_path.read_text(encoding="utf-8"))
        admitted["entity_id"] = "ENT-PREVIOUSLY-ADMITTED"
        admitted["canonical_name"] = "previously admitted detached consumer"
        admitted_path = (
            self.root
            / "lean"
            / "ProofEngineGates"
            / "previously-admitted"
            / "gate.json"
        )
        admitted_path.parent.mkdir(parents=True)
        write_entity_manifest(admitted_path, admitted)

        lock_path = self.root / ".proof-engine" / "data" / "lean-plan-lock.json"
        lock = json.loads(lock_path.read_text(encoding="utf-8"))
        # Model an entity admitted by an earlier scoped transaction after the
        # immutable legacy universe was captured.  It is deliberately off the
        # current root and absent from compatibility_legacy_entity_ids.
        lock["entity_contracts"]["ENT-PREVIOUSLY-ADMITTED"] = dict(
            lock["entity_contracts"]["ENT-SAMPLE"]
        )
        self.assertNotIn(
            "ENT-PREVIOUSLY-ADMITTED",
            lock.get("compatibility_legacy_entity_ids", []),
        )
        lock_path.write_bytes(canonical_bytes(lock))

        upgraded = upgrade_legacy_lean_plan_for_claims(
            self.paths, ["ENT-PREVIOUSLY-ADMITTED"]
        )
        self.assertIn("ENT-PREVIOUSLY-ADMITTED", upgraded["entity_contracts"])
        self.assertIn(
            "ENT-PREVIOUSLY-ADMITTED",
            upgraded["claim_scope_migrated_entities"],
        )

    def test_legacy_plan_claim_upgrade_can_incrementally_add_explicit_scope(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        lock_path = self.root / ".proof-engine" / "data" / "lean-plan-lock.json"
        lock = json.loads(lock_path.read_text(encoding="utf-8"))
        lock.pop("entity_contracts")
        lock.pop("semantic_component_sha256s")
        lock_path.write_bytes(canonical_bytes(lock))
        self.assertEqual(
            main(
                [
                    "--project",
                    str(self.root),
                    "lean",
                    "plan",
                    "upgrade-claims",
                    "--entity",
                    "ENT-SAMPLE",
                ]
            ),
            0,
        )
        first = json.loads(lock_path.read_text(encoding="utf-8"))
        self.assertIn("ENT-SAMPLE", first["entity_contracts"])
        # Re-running an incremental migration is idempotent and keeps the
        # already published scoped contract rather than requiring a full scan.
        self.assertEqual(
            main(
                [
                    "--project",
                    str(self.root),
                    "lean",
                    "plan",
                    "upgrade-claims",
                    "--entity",
                    "ENT-SAMPLE",
                ]
            ),
            0,
        )
        second = json.loads(lock_path.read_text(encoding="utf-8"))
        self.assertEqual(
            first["entity_contracts"]["ENT-SAMPLE"],
            second["entity_contracts"]["ENT-SAMPLE"],
        )

    def test_claim_upgrade_can_add_only_live_descendants_of_active_expansion(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        sample_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        sample = json.loads(sample_path.read_text(encoding="utf-8"))

        child = json.loads(json.dumps(sample))
        child["entity_id"] = "ENT-NEW-EXPANSION-CHILD"
        child["canonical_name"] = "new child created by an active expansion"
        child_path = (
            self.root / "lean" / "ProofEngineGates" / "new-expansion-child" / "gate.json"
        )
        child_path.parent.mkdir(parents=True)
        write_entity_manifest(child_path, child)

        sample["gate_kind"] = "expansion"
        sample["dependencies"] = [
            {
                "entity_id": "ENT-NEW-EXPANSION-CHILD",
                "role": "the exact child exposed by recursive decomposition",
                "reference_id": "REF-SAMPLE",
            }
        ]
        sample["assembly_basis"] = []
        sample["proof_contract"]["decomposition_complete"] = False
        sample["proof_contract"].pop("recipe")
        sample["expansion_contract"] = {
            "completion_rule": "Continue until the declared child DAG is complete.",
            "unresolved_actions": [
                {
                    "id": "EXPAND-CHILD",
                    "question": "Materialize the exact child dependency.",
                    "reference_id": "REF-SAMPLE",
                    "expected_children": "the one declared semantic child",
                    "completion_evidence": "a frozen child manifest",
                }
            ],
        }
        write_entity_manifest(sample_path, sample)
        claims_path = self.root / ".proof-engine" / "data" / "lean-entity-claims.json"
        claims_path.write_bytes(
            canonical_bytes(
                {
                    "schema_version": 1,
                    "claims": {
                        "ENT-SAMPLE#EXPAND-CHILD": {
                            "entity_id": "ENT-SAMPLE",
                            "action_id": "EXPAND-CHILD",
                            "agent_id": "agent-expansion",
                            "mode": "expansion",
                            "started_at": "2099-01-01T00:00:00+00:00",
                            "heartbeat_at": "2099-01-01T00:00:00+00:00",
                            "expires_at": "2099-01-01T01:00:00+00:00",
                        }
                    },
                }
            )
        )
        self.assertEqual(
            main(
                [
                    "--project",
                    str(self.root),
                    "lean",
                    "plan",
                    "upgrade-claims",
                    "--entity",
                    "ENT-NEW-EXPANSION-CHILD",
                ]
            ),
            0,
        )
        lock_path = self.root / ".proof-engine" / "data" / "lean-plan-lock.json"
        upgraded = json.loads(lock_path.read_text(encoding="utf-8"))
        self.assertIn("ENT-NEW-EXPANSION-CHILD", upgraded["entity_contracts"])
        self.assertIn(
            "ENT-NEW-EXPANSION-CHILD", upgraded["compatibility_legacy_entity_ids"]
        )

        # Finishing the parent's decomposition may legitimately turn it into
        # a composite before every newly declared descendant has been migrated.
        # The still-live named expansion claim remains the containment proof
        # for those descendants until the owner releases/rebases it.
        transition_child = json.loads(json.dumps(child))
        transition_child["entity_id"] = "ENT-COMPOSITE-TRANSITION-CHILD"
        transition_child_path = (
            self.root
            / "lean"
            / "ProofEngineGates"
            / "composite-transition-child"
            / "gate.json"
        )
        transition_child_path.parent.mkdir(parents=True)
        write_entity_manifest(transition_child_path, transition_child)
        sample["gate_kind"] = "composite"
        sample["dependencies"].append(
            {
                "entity_id": "ENT-COMPOSITE-TRANSITION-CHILD",
                "role": "a descendant exposed as the parent becomes composite",
                "reference_id": "REF-SAMPLE",
            }
        )
        sample["dependencies"] = sorted(
            sample["dependencies"], key=lambda row: row["entity_id"]
        )
        sample.pop("expansion_contract")
        write_entity_manifest(sample_path, sample)
        self.assertEqual(
            main(
                [
                    "--project",
                    str(self.root),
                    "lean",
                    "plan",
                    "upgrade-claims",
                    "--entity",
                    "ENT-COMPOSITE-TRANSITION-CHILD",
                ]
            ),
            0,
        )

        rogue = json.loads(json.dumps(child))
        rogue["entity_id"] = "ENT-UNRELATED-NEW-SIBLING"
        rogue_path = (
            self.root / "lean" / "ProofEngineGates" / "unrelated-new-sibling" / "gate.json"
        )
        rogue_path.parent.mkdir(parents=True)
        write_entity_manifest(rogue_path, rogue)
        self.assertEqual(
            main(
                [
                    "--project",
                    str(self.root),
                    "lean",
                    "plan",
                    "upgrade-claims",
                    "--entity",
                    "ENT-UNRELATED-NEW-SIBLING",
                ]
            ),
            2,
        )

    def test_decomposition_claim_adopts_explicit_live_root_descendant(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        root_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        root = json.loads(root_path.read_text(encoding="utf-8"))
        child = json.loads(json.dumps(root))
        child["entity_id"] = "ENT-NEW-LIVE-EXPANSION"
        child["canonical_name"] = "new live final-root expansion"
        child["gate_kind"] = "expansion"
        child["assembly_basis"] = []
        child["dependencies"] = [
            {
                "entity_id": "ENT-NEW-LIVE-EXPANSION-SEALED",
                "role": "pre-existing live sibling evidence outside the writable scope",
                "reference_id": "REF-SAMPLE",
            }
        ]
        child["proof_contract"]["decomposition_complete"] = False
        child["proof_contract"].pop("recipe")
        child.pop("adversarial_atomicity_attestation", None)
        child["expansion_contract"] = {
            "completion_rule": "Expose the exact semantic children before implementation.",
            "unresolved_actions": [
                {
                    "id": "EXPAND-LIVE",
                    "question": "Which exact semantic child closes this live root descendant?",
                    "reference_id": "REF-SAMPLE",
                    "expected_children": "one exact child gate",
                    "completion_evidence": "a fenced child contract and mechanical recipe",
                }
            ],
        }
        child_path = (
            self.root
            / "lean"
            / "ProofEngineGates"
            / "new-live-expansion"
            / "gate.json"
        )
        child_path.parent.mkdir(parents=True)
        child_path.write_bytes(canonical_bytes(child))
        sealed = json.loads(json.dumps(root))
        sealed["entity_id"] = "ENT-NEW-LIVE-EXPANSION-SEALED"
        sealed["canonical_name"] = "sealed live sibling dependency"
        sealed_path = (
            self.root
            / "lean"
            / "ProofEngineGates"
            / "sealed-live-dependency"
            / "gate.json"
        )
        sealed_path.parent.mkdir(parents=True)
        write_entity_manifest(sealed_path, sealed)
        root["gate_kind"] = "composite"
        root["dependencies"] = [
            {
                "entity_id": "ENT-NEW-LIVE-EXPANSION",
                "role": "the exact newly exposed expansion child",
                "reference_id": "REF-SAMPLE",
            }
        ]
        root_path.write_bytes(canonical_bytes(root))

        claim = claim_lean_entity(
            self.paths,
            entity_id="ENT-NEW-LIVE-EXPANSION",
            agent_id="live-expansion-owner",
            mode="decomposition",
            decomposition_entity_prefixes=["ENT-NEW-LIVE-EXPANSION"],
            decomposition_folder_prefixes=[
                "lean/ProofEngineGates/new-live-expansion"
            ],
        )

        self.assertEqual(claim["mode"], "decomposition")
        self.assertEqual(
            claim["scope_snapshot"]["sealed_dependency_entity_ids"],
            ["ENT-NEW-LIVE-EXPANSION-SEALED"],
        )
        lock = json.loads(
            (self.root / ".proof-engine" / "data" / "lean-plan-lock.json").read_text(
                encoding="utf-8"
            )
        )
        self.assertIn("ENT-NEW-LIVE-EXPANSION", lock["entity_contracts"])
        with self.assertRaisesRegex(
            ValidationError, "cannot be parked without a delegated child"
        ):
            release_lean_entity_claim(
                self.paths,
                entity_id="ENT-NEW-LIVE-EXPANSION",
                agent_id="live-expansion-owner",
            )

    def test_decomposition_claim_adopts_explicit_off_root_expansion_without_reachability(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        sample_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        sample = json.loads(sample_path.read_text(encoding="utf-8"))
        auxiliary = json.loads(json.dumps(sample))
        auxiliary["entity_id"] = "ENT-AUXILIARY-EXPANSION"
        auxiliary["canonical_name"] = "explicitly reviewed auxiliary expansion"
        auxiliary["gate_kind"] = "expansion"
        auxiliary["assembly_basis"] = []
        auxiliary["dependencies"] = [
            {
                "entity_id": "ENT-SAMPLE",
                "role": "sealed library evidence used by the auxiliary route",
                "reference_id": "REF-SAMPLE",
            }
        ]
        auxiliary["proof_contract"]["decomposition_complete"] = False
        auxiliary["proof_contract"].pop("recipe")
        auxiliary.pop("adversarial_atomicity_attestation", None)
        auxiliary["expansion_contract"] = {
            "completion_rule": "Expose the exact auxiliary child DAG before implementation.",
            "unresolved_actions": [
                {
                    "id": "EXPAND-AUXILIARY",
                    "question": "Which exact child completes the auxiliary route?",
                    "reference_id": "REF-SAMPLE",
                    "expected_children": "the declared sealed child",
                    "completion_evidence": "a fenced exact contract and mechanical recipe",
                }
            ],
        }
        auxiliary_path = (
            self.root
            / "lean"
            / "ProofEngineGates"
            / "auxiliary-expansion"
            / "gate.json"
        )
        auxiliary_path.parent.mkdir(parents=True)
        auxiliary_path.write_bytes(canonical_bytes(auxiliary))

        # A generic scoped migration still refuses to bless an unrelated
        # off-root entity.
        with self.assertRaises(ValidationError):
            upgrade_legacy_lean_plan_for_claims(
                self.paths, ["ENT-AUXILIARY-EXPANSION"]
            )

        claim = claim_lean_entity(
            self.paths,
            entity_id="ENT-AUXILIARY-EXPANSION",
            agent_id="auxiliary-expansion-owner",
            mode="decomposition",
            decomposition_entity_prefixes=["ENT-AUXILIARY-EXPANSION"],
            decomposition_folder_prefixes=[
                "lean/ProofEngineGates/auxiliary-expansion"
            ],
        )
        self.assertEqual(claim["mode"], "decomposition")
        self.assertEqual(
            claim["scope_snapshot"]["sealed_dependency_entity_ids"], ["ENT-SAMPLE"]
        )
        lock = json.loads(
            (self.root / ".proof-engine" / "data" / "lean-plan-lock.json").read_text(
                encoding="utf-8"
            )
        )
        self.assertIn("ENT-AUXILIARY-EXPANSION", lock["entity_contracts"])
        self.assertNotIn(
            "ENT-AUXILIARY-EXPANSION", lock.get("root_reachable_entity_ids", [])
        )
        with self.assertRaisesRegex(
            ValidationError, "cannot be parked without a delegated child"
        ):
            release_lean_entity_claim(
                self.paths,
                entity_id="ENT-AUXILIARY-EXPANSION",
                agent_id="auxiliary-expansion-owner",
            )

    def test_legacy_plan_claim_upgrade_locks_basis_components(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        lock_path = self.root / ".proof-engine" / "data" / "lean-plan-lock.json"
        lock = json.loads(lock_path.read_text(encoding="utf-8"))
        lock.pop("entity_contracts")
        lock.pop("semantic_component_sha256s")
        lock_path.write_bytes(canonical_bytes(lock))
        manifest_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["assembly_basis"][0]["component_ids"].append("SEM-BASIS-ONLY")
        write_entity_manifest(manifest_path, manifest)
        registry_path = (
            self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
        )
        registry = json.loads(registry_path.read_text(encoding="utf-8"))
        registry["components"].append(
            {
                "id": "SEM-BASIS-ONLY",
                "evidence_kind": "reference-definition",
                "reference_id": "REF-SAMPLE",
                "definition": "A basis-only semantic component pinned by the exact gate evidence.",
                "roles": ["object"],
            }
        )
        registry_path.write_bytes(canonical_bytes(registry))
        self.assertEqual(
            main(
                [
                    "--project",
                    str(self.root),
                    "lean",
                    "plan",
                    "upgrade-claims",
                    "--entity",
                    "ENT-SAMPLE",
                ]
            ),
            0,
        )
        upgraded = json.loads(lock_path.read_text(encoding="utf-8"))
        self.assertIn(
            "SEM-BASIS-ONLY",
            upgraded["entity_contracts"]["ENT-SAMPLE"][
                "semantic_component_closure_ids"
            ],
        )

    def test_component_add_idempotently_merges_roles_and_rejects_identity_drift(self) -> None:
        registry_path = (
            self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
        )
        command = [
            "--project",
            str(self.root),
            "lean",
            "component",
            "add",
            "SEM-DEMO-HELPER",
            "--declaration",
            "Demo.helper",
            "--definition",
            "The exact canonical sample proposition Demo.helper.",
            "--role",
            "carrier",
        ]
        self.assertEqual(main(command), 0)
        first = registry_path.read_bytes()
        registry = json.loads(first.decode("utf-8"))
        component = next(row for row in registry["components"] if row["id"] == "SEM-DEMO-HELPER")
        self.assertEqual(
            component["roles"],
            ["carrier", "normalization", "object", "scope"],
        )
        self.assertEqual(main(command), 0)
        self.assertEqual(registry_path.read_bytes(), first)
        self.assertEqual(
            main(
                [
                    *command[:9],
                    "A different mathematical definition that must be rejected.",
                    *command[10:],
                ]
            ),
            2,
        )
        self.assertEqual(registry_path.read_bytes(), first)

    def test_component_definition_rebind_requires_explicit_correction_scope(self) -> None:
        existing = {
            "id": "SEM-DEMO-OUTPUT",
            "evidence_kind": "gate-output-definition",
            "producer_entity_id": "ENT-DEMO",
            "planned_declaration": "Demo.close",
            "reference_id": "REF-DEMO",
            "definition": "The stale reviewed semantic output definition.",
            "roles": ["object"],
        }
        expected = {
            **existing,
            "definition": "The corrected reviewed semantic output definition.",
        }
        with self.assertRaisesRegex(ValidationError, "identity drifted in: definition"):
            _merge_component_roles(existing.copy(), expected, ["object"])

        corrected = existing.copy()
        self.assertTrue(
            _merge_component_roles(
                corrected,
                expected,
                ["object"],
                allow_correction_gate_output_definition_rebind=True,
            )
        )
        self.assertEqual(corrected["definition"], expected["definition"])

        wrong_producer = {**expected, "producer_entity_id": "ENT-OTHER"}
        with self.assertRaisesRegex(ValidationError, "identity drifted"):
            _merge_component_roles(
                existing.copy(),
                wrong_producer,
                ["object"],
                allow_correction_gate_output_definition_rebind=True,
            )

    def test_component_write_automatically_reconciles_exact_consumer_scope(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        lock_path = self.root / ".proof-engine" / "data" / "lean-plan-lock.json"
        before = json.loads(lock_path.read_text(encoding="utf-8"))
        previous_hash = before["semantic_component_sha256s"]["SEM-DEMO-HELPER"]

        self.assertEqual(
            main(
                [
                    "--project",
                    str(self.root),
                    "lean",
                    "component",
                    "add",
                    "SEM-DEMO-HELPER",
                    "--declaration",
                    "Demo.helper",
                    "--definition",
                    "The exact canonical sample proposition Demo.helper.",
                    "--role",
                    "carrier",
                ]
            ),
            0,
        )
        after = json.loads(lock_path.read_text(encoding="utf-8"))
        self.assertNotEqual(
            after["semantic_component_sha256s"]["SEM-DEMO-HELPER"],
            previous_hash,
        )
        self.assertIn("ENT-SAMPLE", after["claim_scope_migrated_entities"])
        self.assertNotIn(
            "ENT-SAMPLE", after.get("explicit_claim_scope_blockers", {})
        )

    def test_component_write_never_silently_rebases_an_active_claim(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="kernel-worker",
            mode="kernelization",
        )
        lock_path = self.root / ".proof-engine" / "data" / "lean-plan-lock.json"
        before = json.loads(lock_path.read_text(encoding="utf-8"))
        previous_hash = before["semantic_component_sha256s"]["SEM-DEMO-HELPER"]

        self.assertEqual(
            main(
                [
                    "--project",
                    str(self.root),
                    "lean",
                    "component",
                    "add",
                    "SEM-DEMO-HELPER",
                    "--declaration",
                    "Demo.helper",
                    "--definition",
                    "The exact canonical sample proposition Demo.helper.",
                    "--role",
                    "carrier",
                ]
            ),
            0,
        )
        after = json.loads(lock_path.read_text(encoding="utf-8"))
        self.assertEqual(
            after["semantic_component_sha256s"]["SEM-DEMO-HELPER"],
            previous_hash,
        )
        drift = inspect_lean_claim_drift(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="kernel-worker",
        )
        self.assertEqual(drift["classification"], "true-drift")

    def test_checker_refresh_repins_inputs_without_redefining_check(self) -> None:
        input_path = self.root / "check-input.txt"
        write(input_path, "generation one\n")
        checks = json.loads(self.paths.checks.read_text(encoding="utf-8"))
        checks["checks"].append(
            {
                "id": "CHECK-REFRESH-SAMPLE",
                "kind": "script",
                "command": [sys.executable, "-c", "raise SystemExit(0)"],
                "cwd": ".",
                "timeout_seconds": 30,
                "required_exit_code": 0,
                "required_stdout_regex": None,
                "assumptions": [],
                "inputs": [
                    {
                        "path": "check-input.txt",
                        "sha256": sha256_file(input_path),
                        "forbidden_tokens": [],
                    }
                ],
            }
        )
        self.paths.checks.write_bytes(canonical_bytes(checks))
        write(input_path, "generation two\n")

        self.assertEqual(
            main(
                [
                    "--project",
                    str(self.root),
                    "checker",
                    "refresh",
                    "CHECK-REFRESH-SAMPLE",
                ]
            ),
            0,
        )
        refreshed = json.loads(self.paths.checks.read_text(encoding="utf-8"))
        row = next(
            item
            for item in refreshed["checks"]
            if item["id"] == "CHECK-REFRESH-SAMPLE"
        )
        self.assertEqual(row["inputs"][0]["sha256"], sha256_file(input_path))
        self.assertEqual(
            row["command"], [sys.executable, "-c", "raise SystemExit(0)"]
        )

    def test_component_refresh_updates_only_the_official_parser_hash(self) -> None:
        command = [
            "--project",
            str(self.root),
            "lean",
            "component",
            "add",
            "SEM-DEMO-HELPER",
            "--declaration",
            "Demo.helper",
            "--definition",
            "The exact canonical sample proposition Demo.helper.",
            "--role",
            "carrier",
        ]
        self.assertEqual(main(command), 0)
        registry_path = (
            self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
        )
        before = next(
            row
            for row in json.loads(registry_path.read_text(encoding="utf-8"))["components"]
            if row["id"] == "SEM-DEMO-HELPER"
        )
        write(
            self.root / "lean" / "Demo" / "A.lean",
            "namespace Demo\ndef helper : Prop := True ∧ True\nend Demo\n",
        )
        self.assertEqual(
            main(
                [
                    "--project",
                    str(self.root),
                    "lean",
                    "component",
                    "refresh",
                    "SEM-DEMO-HELPER",
                ]
            ),
            0,
        )
        after = next(
            row
            for row in json.loads(registry_path.read_text(encoding="utf-8"))["components"]
            if row["id"] == "SEM-DEMO-HELPER"
        )
        self.assertNotEqual(before["declaration_sha256"], after["declaration_sha256"])
        self.assertEqual(
            {key: value for key, value in before.items() if key != "declaration_sha256"},
            {key: value for key, value in after.items() if key != "declaration_sha256"},
        )

    def test_component_remove_requires_zero_gate_and_component_consumers(self) -> None:
        registry_path = (
            self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
        )
        registry = json.loads(registry_path.read_text(encoding="utf-8"))
        retired = {
            "id": "SEM-DEMO-RETIRED-WRAPPER",
            "evidence_kind": "reference-definition",
            "reference_id": "REF-SAMPLE",
            "definition": "A retired wrapper component used only to test safe registry cleanup.",
            "roles": ["object"],
        }
        registry["components"].append(retired)
        registry["components"].sort(key=lambda row: row["id"])
        registry_path.write_bytes(canonical_bytes(registry))

        manifest_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["proof_contract"]["recipe"][0]["uses"].append(
            "component:SEM-DEMO-RETIRED-WRAPPER"
        )
        write_entity_manifest(manifest_path, manifest)
        command = [
            "--project",
            str(self.root),
            "lean",
            "component",
            "remove",
            "SEM-DEMO-RETIRED-WRAPPER",
        ]
        self.assertEqual(main(command), 2)
        self.assertIn(
            "SEM-DEMO-RETIRED-WRAPPER",
            {
                row["id"]
                for row in json.loads(registry_path.read_text(encoding="utf-8"))[
                    "components"
                ]
            },
        )

        manifest["proof_contract"]["recipe"][0]["uses"].pop()
        write_entity_manifest(manifest_path, manifest)
        self.assertEqual(main(command), 0)
        self.assertNotIn(
            "SEM-DEMO-RETIRED-WRAPPER",
            {
                row["id"]
                for row in json.loads(registry_path.read_text(encoding="utf-8"))[
                    "components"
                ]
            },
        )

    def test_claim_scope_ignores_ambient_component_drift_but_rejects_local_drift(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="agent-one",
            mode="kernelization",
        )
        components_path = (
            self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
        )
        components = json.loads(components_path.read_text(encoding="utf-8"))
        components["components"].append(
            {
                "id": "SEM-AMBIENT-PAPER-OBJECT",
                "evidence_kind": "reference-definition",
                "reference_id": "REF-SAMPLE",
                "definition": "An unrelated pinned paper object edited by another active worker.",
                "roles": ["object"],
            }
        )
        components_path.write_bytes(canonical_bytes(components))
        drift = inspect_lean_claim_drift(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="agent-one",
        )
        self.assertEqual(drift["classification"], "ambient-drift")
        self.assertEqual(drift["true_drift"], [])
        self.assertEqual(drift["ambient_component_changes"], ["SEM-AMBIENT-PAPER-OBJECT"])
        build_report, _, _ = entity_build_target(self.paths, "ENT-SAMPLE")
        self.assertFalse(build_report.errors, build_report.errors)

        ambient_manifest = (
            self.root / "lean" / "ProofEngineGates" / "ambient" / "gate.json"
        )
        ambient_manifest.parent.mkdir(parents=True)
        ambient_manifest.write_bytes(
            canonical_bytes({"draft": "an unrelated gate generation still being edited"})
        )
        drift = inspect_lean_claim_drift(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="agent-one",
        )
        self.assertEqual(drift["classification"], "ambient-drift")
        self.assertEqual(
            drift["ambient_manifest_changes"],
            ["lean/ProofEngineGates/ambient/gate.json"],
        )
        build_report, _, _ = entity_build_target(self.paths, "ENT-SAMPLE")
        self.assertFalse(build_report.errors, build_report.errors)

        components["components"][-1] = {"draft": "concurrent sibling row"}
        components_path.write_bytes(canonical_bytes(components))
        drift = inspect_lean_claim_drift(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="agent-one",
        )
        self.assertEqual(drift["classification"], "ambient-drift")
        self.assertEqual(
            drift["ambient_component_changes"],
            ["<unscoped-registry-edit-in-progress>"],
        )
        build_report, _, _ = entity_build_target(self.paths, "ENT-SAMPLE")
        self.assertFalse(build_report.errors, build_report.errors)

        components["components"][0]["roles"] = [
            "carrier",
            "normalization",
            "object",
            "scope",
        ]
        components_path.write_bytes(canonical_bytes(components))
        drift = inspect_lean_claim_drift(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="agent-one",
        )
        self.assertEqual(drift["classification"], "true-drift")
        self.assertTrue(
            any("SEM-DEMO-HELPER" in message for message in drift["true_drift"]),
            drift,
        )
        with self.assertRaisesRegex(Exception, "true semantic drift"):
            require_lean_entity_claim(
                self.paths,
                entity_id="ENT-SAMPLE",
                agent_id="agent-one",
                mode="kernelization",
            )

    def test_claim_does_not_scan_an_unrelated_incomplete_gate_generation(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        ambient_manifest = (
            self.root / "lean" / "ProofEngineGates" / "ambient" / "gate.json"
        )
        ambient_manifest.parent.mkdir(parents=True)
        ambient_manifest.write_bytes(canonical_bytes({"draft": "not a complete manifest yet"}))
        row = claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="agent-one",
            mode="kernelization",
        )
        self.assertEqual(row["scope_snapshot"]["entity_id"], "ENT-SAMPLE")

    def test_claim_and_release_do_not_render_global_coverage_under_lock(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        with patch(
            "proof_engine.lean_graph._lean_work_coverage_unlocked",
            side_effect=AssertionError("focused ownership must not render global coverage"),
        ):
            row = claim_lean_entity(
                self.paths,
                entity_id="ENT-SAMPLE",
                agent_id="agent-one",
                mode="kernelization",
            )
            milestone = release_lean_entity_claim(
                self.paths,
                entity_id="ENT-SAMPLE",
                agent_id="agent-one",
            )
        self.assertTrue(row["coverage_refresh_deferred"])
        self.assertEqual(milestone["entity_id"], "ENT-SAMPLE")

    def test_claim_requirement_hashes_only_the_claimed_closure(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="agent-one",
            mode="kernelization",
        )
        components_path = (
            self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
        )
        components = json.loads(components_path.read_text(encoding="utf-8"))
        components["components"].append({"draft": "unrelated concurrent row"})
        components_path.write_bytes(canonical_bytes(components))
        with patch.object(
            Path,
            "rglob",
            side_effect=AssertionError("claim drift must not scan ambient manifests"),
        ):
            row = require_lean_entity_claim(
                self.paths,
                entity_id="ENT-SAMPLE",
                agent_id="agent-one",
                mode="kernelization",
            )
        self.assertEqual(row["entity_id"], "ENT-SAMPLE")

    def test_bounded_frontier_retries_a_concurrent_selected_status_change(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        import proof_engine.lean_graph as lean_graph_module

        original = lean_graph_module._load_entity_status
        calls = 0

        def staged_status(config):
            nonlocal calls
            calls += 1
            statuses = original(config)
            if calls == 2:
                statuses = dict(statuses)
                statuses["ENT-SAMPLE"] = {"state": "needs-correction"}
            return statuses

        with patch(
            "proof_engine.lean_graph._load_entity_status",
            side_effect=staged_status,
        ):
            frontier = lean_work_frontier(self.paths, limit=1)
        self.assertGreaterEqual(calls, 4)
        row = next(
            item for item in frontier["entities"] if item["entity_id"] == "ENT-SAMPLE"
        )
        self.assertTrue(row["claim_ready"])

    def test_claim_rebases_when_only_the_global_plan_generation_changes(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        row = claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="agent-one",
            mode="kernelization",
        )
        lock_path = self.root / ".proof-engine" / "data" / "lean-plan-lock.json"
        lock = json.loads(lock_path.read_text(encoding="utf-8"))
        lock["plan_sha256"] = "f" * 64
        lock_path.write_bytes(canonical_bytes(lock))
        drift = inspect_lean_claim_drift(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="agent-one",
        )
        self.assertEqual(drift["classification"], "ambient-drift")
        self.assertTrue(drift["compatible_refreeze"])
        rebased = require_lean_entity_claim(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="agent-one",
            mode="kernelization",
        )
        self.assertEqual(rebased["scope_snapshot"]["scope_sha256"], row["scope_snapshot"]["scope_sha256"])
        self.assertEqual(rebased["scope_snapshot"]["plan_sha256"], "f" * 64)
        self.assertEqual(rebased["ambient_rebase_count"], 1)

    def test_focused_build_uses_claim_snapshot_across_global_refreeze(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="agent-one",
            mode="kernelization",
        )
        authorized = require_lean_entity_claim(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="agent-one",
            mode="kernelization",
        )

        # Simulate another coordinator publishing a later global generation
        # after this worker's claim was validated.  The worker's live manifest
        # and component row still match its immutable claim snapshot.
        lock_path = self.root / ".proof-engine" / "data" / "lean-plan-lock.json"
        lock = json.loads(lock_path.read_text(encoding="utf-8"))
        lock["plan_sha256"] = "f" * 64
        lock["entity_contracts"]["ENT-SAMPLE"]["manifest_sha256"] = "e" * 64
        lock["semantic_component_sha256s"]["SEM-DEMO-HELPER"] = "d" * 64
        lock_path.write_bytes(canonical_bytes(lock))

        focused, entity, _ = entity_build_target(
            self.paths,
            "ENT-SAMPLE",
            claim_scope_snapshot=authorized["scope_snapshot"],
        )
        self.assertFalse(focused.errors, focused.errors)
        self.assertEqual(entity["entity_id"], "ENT-SAMPLE")

        # The snapshot is not a bypass: changing the claimed manifest itself
        # remains true drift and blocks the focused build.
        manifest_path = (
            self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        )
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["mathematical_definition"]["statement"] = (
            "A changed proposition inside the claimed proof cone."
        )
        write_entity_manifest(manifest_path, manifest)
        drifted, _, _ = entity_build_target(
            self.paths,
            "ENT-SAMPLE",
            claim_scope_snapshot=authorized["scope_snapshot"],
        )
        self.assertTrue(
            any("true manifest drift inside claimed closure" in error for error in drifted.errors),
            drifted.errors,
        )

    def test_atomic_gate_may_plan_and_produce_its_own_semantic_definition(self) -> None:
        components_path = (
            self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
        )
        components = json.loads(components_path.read_text(encoding="utf-8"))
        components["components"].append(
            {
                "id": "SEM-DEMO-GATE-OUTPUT",
                "evidence_kind": "gate-output-definition",
                "producer_entity_id": "ENT-SAMPLE",
                "planned_declaration": "Demo.sampleOutput",
                "reference_id": "REF-SAMPLE",
                "definition": "The exact semantic definition constructed by the sample gate.",
                "roles": ["object"],
            }
        )
        components_path.write_bytes(canonical_bytes(components))
        manifest_path = (
            self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        )
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["mathematical_definition"]["semantic_profile"]["component_ids"][
            "object"
        ] = "SEM-DEMO-GATE-OUTPUT"
        manifest["proof_contract"]["recipe"][0]["output_component_ids"] = [
            "SEM-DEMO-GATE-OUTPUT",
            "SEM-DEMO-HELPER",
        ]
        write_entity_manifest(manifest_path, manifest)

        report = freeze_lean_plan(self.paths, ["ENT-SAMPLE"])

        self.assertFalse(report.errors, report.errors)
        output = next(
            component
            for component in report.payload["semantic_entities"][0][
                "semantic_components"
            ]
            if component["id"] == "SEM-DEMO-GATE-OUTPUT"
        )
        self.assertFalse(output["materialized"])
        self.assertEqual(output["producer_entity_id"], "ENT-SAMPLE")

    def test_gate_output_component_may_materialize_as_exact_close_theorem(self) -> None:
        components_path = (
            self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
        )
        components = json.loads(components_path.read_text(encoding="utf-8"))
        components["components"].append(
            {
                "id": "SEM-DEMO-CLOSE-OUTPUT",
                "evidence_kind": "gate-output-definition",
                "producer_entity_id": "ENT-SAMPLE",
                "planned_declaration": "Demo.Sample_kernelOnly",
                "reference_id": "REF-SAMPLE",
                "definition": "The exact proved proposition exposed by the sample close theorem.",
                "roles": ["object"],
            }
        )
        components_path.write_bytes(canonical_bytes(components))
        manifest_path = (
            self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        )
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["lean_contract"]["close_declaration"] = "Demo.Sample_kernelOnly"
        manifest["proof_contract"]["recipe"][0]["produces"] = (
            "Demo.Sample_kernelOnly"
        )
        write(
            self.root / "lean" / "ProofEngineGates" / "sample" / "Entry.lean",
            "import Demo.A\nnamespace Demo\ndef SampleGate : Prop := helper\n"
            "theorem Sample_kernelOnly : SampleGate := by trivial\nend Demo\n",
        )
        manifest["mathematical_definition"]["semantic_profile"]["component_ids"][
            "object"
        ] = "SEM-DEMO-CLOSE-OUTPUT"
        manifest["proof_contract"]["recipe"][0]["output_component_ids"] = [
            "SEM-DEMO-CLOSE-OUTPUT",
            "SEM-DEMO-HELPER",
        ]
        write_entity_manifest(manifest_path, manifest)

        report = freeze_lean_plan(self.paths, ["ENT-SAMPLE"])

        self.assertFalse(report.errors, report.errors)
        output = next(
            component
            for component in report.payload["semantic_entities"][0][
                "semantic_components"
            ]
            if component["id"] == "SEM-DEMO-CLOSE-OUTPUT"
        )
        self.assertTrue(output["materialized"])
        self.assertEqual(output["materialization_kind"], "close-theorem")
        self.assertEqual(output["declaration"], "Demo.Sample_kernelOnly")

    def test_gate_may_plan_its_own_unmaterialized_close_theorem_output(self) -> None:
        entry = self.root / "lean" / "ProofEngineGates" / "sample" / "Entry.lean"
        write(
            entry,
            "import Demo.A\nnamespace Demo\ndef SampleGate : Prop := helper\nend Demo\n",
        )
        components_path = (
            self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
        )
        components = json.loads(components_path.read_text(encoding="utf-8"))
        components["components"].append(
            {
                "id": "SEM-DEMO-FUTURE-CLOSE-OUTPUT",
                "evidence_kind": "gate-output-definition",
                "producer_entity_id": "ENT-SAMPLE",
                "planned_declaration": "Demo.futureCloseSampleProof",
                "reference_id": "REF-SAMPLE",
                "definition": "The exact proposition to be proved by the future sample close theorem.",
                "roles": ["object"],
            }
        )
        components_path.write_bytes(canonical_bytes(components))
        manifest_path = (
            self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        )
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["lean_contract"]["close_declaration"] = "Demo.futureCloseSampleProof"
        manifest["mathematical_definition"]["semantic_profile"]["component_ids"][
            "object"
        ] = "SEM-DEMO-FUTURE-CLOSE-OUTPUT"
        manifest["proof_contract"]["recipe"][0]["output_component_ids"] = [
            "SEM-DEMO-FUTURE-CLOSE-OUTPUT",
            "SEM-DEMO-HELPER",
        ]
        manifest["proof_contract"]["recipe"][0]["produces"] = (
            "Demo.futureCloseSampleProof"
        )
        write_entity_manifest(manifest_path, manifest)

        planned = freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        self.assertFalse(planned.errors, planned.errors)
        output = next(
            component
            for component in planned.payload["semantic_entities"][0][
                "semantic_components"
            ]
            if component["id"] == "SEM-DEMO-FUTURE-CLOSE-OUTPUT"
        )
        self.assertFalse(output["materialized"])
        self.assertIsNone(output["materialization_kind"])

        focused = scan_lean_graph(self.paths, focus_entity_id="ENT-SAMPLE")
        self.assertTrue(
            any("ENT-SAMPLE is not fully materialized" in error for error in focused.errors),
            focused.errors,
        )
        self.assertFalse(
            any("reference-only semantic component" in error for error in focused.errors),
            focused.errors,
        )

    def test_gate_output_theorem_must_be_the_producer_close_theorem(self) -> None:
        entry = self.root / "lean" / "ProofEngineGates" / "sample" / "Entry.lean"
        write(
            entry,
            "import Demo.A\nnamespace Demo\ndef SampleGate : Prop := helper\n"
            "theorem closeSampleProof : SampleGate := by trivial\n"
            "theorem unrelatedProof : helper := by trivial\nend Demo\n",
        )
        components_path = (
            self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
        )
        components = json.loads(components_path.read_text(encoding="utf-8"))
        components["components"].append(
            {
                "id": "SEM-DEMO-WRONG-OUTPUT",
                "evidence_kind": "gate-output-definition",
                "producer_entity_id": "ENT-SAMPLE",
                "planned_declaration": "Demo.unrelatedProof",
                "reference_id": "REF-SAMPLE",
                "definition": "An unrelated theorem that must not impersonate the gate output.",
                "roles": ["object"],
            }
        )
        components_path.write_bytes(canonical_bytes(components))
        manifest_path = (
            self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        )
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["mathematical_definition"]["semantic_profile"]["component_ids"][
            "object"
        ] = "SEM-DEMO-WRONG-OUTPUT"
        manifest["proof_contract"]["recipe"][0]["output_component_ids"] = [
            "SEM-DEMO-HELPER",
            "SEM-DEMO-WRONG-OUTPUT",
        ]
        write_entity_manifest(manifest_path, manifest)

        with self.assertRaisesRegex(
            Exception,
            r"materialized as theorem Demo\.unrelatedProof, but producer ENT-SAMPLE "
            r"closes with Demo\.closeSampleProof",
        ):
            freeze_lean_plan(self.paths, ["ENT-SAMPLE"])

    def test_gate_output_cannot_materialize_as_the_unresolved_gate(self) -> None:
        components_path = (
            self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
        )
        components = json.loads(components_path.read_text(encoding="utf-8"))
        components["components"].append(
            {
                "id": "SEM-DEMO-GATE-IMPERSONATION",
                "evidence_kind": "gate-output-definition",
                "producer_entity_id": "ENT-SAMPLE",
                "planned_declaration": "Demo.SampleGate",
                "reference_id": "REF-SAMPLE",
                "definition": "The unresolved Gate declaration must not serve as its own evidence.",
                "roles": ["object"],
            }
        )
        components_path.write_bytes(canonical_bytes(components))
        manifest_path = (
            self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        )
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["mathematical_definition"]["semantic_profile"]["component_ids"][
            "object"
        ] = "SEM-DEMO-GATE-IMPERSONATION"
        manifest["proof_contract"]["recipe"][0]["output_component_ids"] = [
            "SEM-DEMO-GATE-IMPERSONATION",
            "SEM-DEMO-HELPER",
        ]
        write_entity_manifest(manifest_path, manifest)

        with self.assertRaisesRegex(
            Exception,
            r"cannot materialize as unresolved Gate Demo\.SampleGate",
        ):
            freeze_lean_plan(self.paths, ["ENT-SAMPLE"])

    def test_refreeze_prunes_retired_status_and_planned_component(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        status_path = self.root / ".proof-engine" / "data" / "lean-entity-status.json"
        status = json.loads(status_path.read_text(encoding="utf-8"))
        status["entities"]["ENT-RETIRED"] = {"state": "open"}
        status_path.write_bytes(canonical_bytes(status))

        components_path = (
            self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
        )
        components = json.loads(components_path.read_text(encoding="utf-8"))
        components["components"].append(
            {
                "id": "SEM-PLANNED-ENT-RETIRED",
                "evidence_kind": "reference-definition",
                "reference_id": "REF-DEMO",
                "definition": "A retired migration placeholder with no gate.",
                "roles": ["object"],
            }
        )
        components_path.write_bytes(canonical_bytes(components))

        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])

        refreshed_status = json.loads(status_path.read_text(encoding="utf-8"))
        self.assertNotIn("ENT-RETIRED", refreshed_status["entities"])
        refreshed_components = json.loads(components_path.read_text(encoding="utf-8"))
        self.assertNotIn(
            "SEM-PLANNED-ENT-RETIRED",
            {row["id"] for row in refreshed_components["components"]},
        )

    def test_refreeze_prunes_replaced_zero_consumer_planned_component(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        components_path = (
            self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
        )
        components = json.loads(components_path.read_text(encoding="utf-8"))
        components["components"].append(
            {
                "id": "SEM-PLANNED-ENT-SAMPLE",
                "evidence_kind": "reference-definition",
                "reference_id": "REF-DEMO",
                "definition": "A replaced migration placeholder with no consumer.",
                "roles": ["object"],
            }
        )
        components_path.write_bytes(canonical_bytes(components))

        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])

        refreshed_components = json.loads(
            components_path.read_text(encoding="utf-8")
        )
        self.assertNotIn(
            "SEM-PLANNED-ENT-SAMPLE",
            {row["id"] for row in refreshed_components["components"]},
        )

    def test_freeze_connects_materialized_gate_through_proposed_semantic_root(self) -> None:
        main_path = self.root / "lean" / "Demo" / "Main.lean"
        main_path.write_text(
            "import Demo.A\nnamespace Demo\ntheorem main : helper := by trivial\nend Demo\n",
            encoding="utf-8",
        )
        subprocess.run(["git", "add", "."], cwd=self.root, check=True)
        subprocess.run(
            ["git", "commit", "-qm", "disconnect gate implementation from Lean root"],
            cwd=self.root,
            check=True,
        )

        report = freeze_lean_plan(self.paths, ["ENT-SAMPLE"])

        self.assertFalse(
            any(
                "ProofEngineGates.sample.Entry" in message
                and "orphaned or changed outside the main chain" in message
                for message in report.errors
            )
        )

    def test_atomic_gate_without_fresh_agent_attestation_requires_review(self) -> None:
        manifest_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        del manifest["adversarial_atomicity_attestation"]
        manifest_path.write_bytes(canonical_bytes(manifest))
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        coverage = lean_work_coverage(self.paths)
        row = next(
            item for item in coverage["entities"] if item["entity_id"] == "ENT-SAMPLE"
        )
        self.assertEqual(row["lifecycle_phase"], "kernelization-ready")
        self.assertFalse(row["claim_ready"])
        self.assertTrue(row["review_required"])
        self.assertTrue(row["review_ready"])

    def test_stale_optional_attestation_is_not_exposed_as_current(self) -> None:
        manifest_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["proof_contract"]["acceptance"] = (
            "A changed contract that was not independently reviewed or signed."
        )
        manifest_path.write_bytes(canonical_bytes(manifest))
        with self.assertRaisesRegex(ValidationError, "contract hash drifted"):
            validate_atomicity_attestation(manifest)
        report = freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        entity = next(row for row in report.payload["semantic_entities"]
                      if row["entity_id"] == "ENT-SAMPLE")
        self.assertIsNone(entity["adversarial_atomicity_attestation"])
        self.assertNotEqual(
            manifest["adversarial_atomicity_attestation"]["contract_sha256"],
            build_atomicity_attestation(
                manifest, reviewer="fixture", reviewed_at_utc="2026-08-08T00:00:00Z",
                fresh_agent_simulation="Synthetic changed-contract review. " * 8,
                failure_probe="Synthetic exact-input failure probes. " * 8,
                black_box_audit="Synthetic source-bound review only. " * 8,
            )["contract_sha256"],
        )

    def test_basis_cannot_claim_a_component_absent_from_its_signature(self) -> None:
        write(
            self.root / "lean" / "Demo" / "Other.lean",
            "namespace Demo\ndef otherObject : Prop := True\nend Demo\n",
        )
        write(
            self.root / "lean" / "Demo" / "Main.lean",
            "import Demo.A\nimport Demo.Other\nimport ProofEngineGates.sample.Entry\n"
            "namespace Demo\ntheorem main (_h : SampleGate) : helper := by trivial\nend Demo\n",
        )
        components_path = self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
        components = json.loads(components_path.read_text(encoding="utf-8"))
        components["components"].append(
            {
                "id": "SEM-DEMO-OTHER",
                "evidence_kind": "lean-definition",
                "declaration": "Demo.otherObject",
                "declaration_sha256": sha256_bytes(
                    "def otherObject : Prop := True\nend Demo\n".encode("utf-8")
                ),
                "definition": "A distinct proposition that the sample basis does not mention.",
                "roles": ["object"],
            }
        )
        components_path.write_bytes(canonical_bytes(components))
        manifest_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["assembly_basis"][0]["component_ids"] = ["SEM-DEMO-OTHER"]
        write_entity_manifest(manifest_path, manifest)
        with self.assertRaisesRegex(Exception, "signature does not bind claimed semantic components"):
            freeze_lean_plan(self.paths, ["ENT-SAMPLE"])

    def test_named_argument_assignment_does_not_truncate_a_basis_signature(self) -> None:
        producer_path = self.root / "lean" / "Demo" / "Producer.lean"
        producer_block = (
            "theorem exactNamed (value : Nat) : helper := by trivial\nend Demo\n"
        )
        write(
            producer_path,
            "import Demo.A\nnamespace Demo\n" + producer_block,
        )
        entry_path = self.root / "lean" / "ProofEngineGates" / "sample" / "Entry.lean"
        write(
            entry_path,
            "import Demo.Producer\nnamespace Demo\ndef SampleGate : Prop := helper\n"
            "theorem closeSampleProof : SampleGate := by\n"
            "  exact exactNamed (value := 1)\nend Demo\n",
        )
        manifest_path = entry_path.parent / "gate.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["assembly_basis"] = [
            {
                "declaration": "Demo.exactNamed",
                "role": "the exact producer whose consumer uses a named argument",
                "check_id": None,
                "declaration_sha256": sha256_bytes(producer_block.encode("utf-8")),
                "component_ids": ["SEM-DEMO-HELPER"],
            }
        ]
        recipe = manifest["proof_contract"]["recipe"][0]
        recipe["uses"] = ["basis:Demo.exactNamed"]
        recipe["bindings"] = [
            {
                "source": "basis:Demo.exactNamed",
                "role": "the exact producer on the sample component",
                "instantiation": "set the natural value parameter to one",
            }
        ]
        write_entity_manifest(manifest_path, manifest)
        report = freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        self.assertFalse(report.errors, report.errors)

    def test_multiple_components_per_role_must_occur_in_the_gate_interface(self) -> None:
        other_block = "def otherObject : Prop := True\nend Demo\n"
        producer_block = (
            "theorem exactBoth : helper ∧ otherObject := by exact ⟨trivial, trivial⟩\n"
            "end Demo\n"
        )
        write(
            self.root / "lean" / "Demo" / "Other.lean",
            "namespace Demo\n" + other_block,
        )
        write(
            self.root / "lean" / "Demo" / "Producer.lean",
            "import Demo.A\nimport Demo.Other\nnamespace Demo\n" + producer_block,
        )
        write(
            self.root / "lean" / "Demo" / "Main.lean",
            "import Demo.A\nimport Demo.Other\nimport ProofEngineGates.sample.Entry\n"
            "namespace Demo\ntheorem main (_h : SampleGate) : helper := by trivial\nend Demo\n",
        )
        entry_path = self.root / "lean" / "ProofEngineGates" / "sample" / "Entry.lean"
        write(
            entry_path,
            "import Demo.Producer\nnamespace Demo\ndef SampleGate : Prop := helper ∧ otherObject\n"
            "theorem closeSampleProof : SampleGate := by exact exactBoth\nend Demo\n",
        )
        components_path = self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
        components = json.loads(components_path.read_text(encoding="utf-8"))
        components["components"].append(
            {
                "id": "SEM-DEMO-OTHER",
                "evidence_kind": "lean-definition",
                "declaration": "Demo.otherObject",
                "declaration_sha256": sha256_bytes(other_block.encode("utf-8")),
                "definition": "The second exact proposition required by the sample interface.",
                "roles": ["object"],
            }
        )
        components_path.write_bytes(canonical_bytes(components))
        manifest_path = entry_path.parent / "gate.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["mathematical_definition"]["semantic_profile"]["component_ids"]["object"] = [
            "SEM-DEMO-HELPER",
            "SEM-DEMO-OTHER",
        ]
        manifest["assembly_basis"] = [
            {
                "declaration": "Demo.exactBoth",
                "role": "the premise-free theorem on both exact semantic objects",
                "check_id": None,
                "declaration_sha256": sha256_bytes(producer_block.encode("utf-8")),
                "component_ids": ["SEM-DEMO-HELPER", "SEM-DEMO-OTHER"],
            }
        ]
        recipe = manifest["proof_contract"]["recipe"][0]
        recipe["uses"] = ["basis:Demo.exactBoth"]
        recipe["bindings"] = [
            {
                "source": "basis:Demo.exactBoth",
                "role": "the theorem producing both interface components",
                "instantiation": "use Demo.exactBoth without parameters",
            }
        ]
        recipe["output_component_ids"] = ["SEM-DEMO-HELPER", "SEM-DEMO-OTHER"]
        write_entity_manifest(manifest_path, manifest)
        report = freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        self.assertFalse(report.errors, report.errors)

        write(
            entry_path,
            "import Demo.Producer\nnamespace Demo\ndef SampleGate : Prop := helper\n"
            "theorem closeSampleProof : SampleGate := by exact exactBoth.1\nend Demo\n",
        )
        build_report, _, _ = entity_build_target(self.paths, "ENT-SAMPLE")
        self.assertTrue(
            any("gate interface does not depend on declared semantic components" in row
                for row in build_report.errors),
            build_report.errors,
        )

    def test_gate_interface_rejects_an_unregistered_semantic_object(self) -> None:
        hidden_block = "def hiddenObject : Prop := True\nend Demo\n"
        write(
            self.root / "lean" / "Demo" / "Hidden.lean",
            "namespace Demo\n" + hidden_block,
        )
        entry_path = self.root / "lean" / "ProofEngineGates" / "sample" / "Entry.lean"
        write(
            entry_path,
            "import Demo.A\nimport Demo.Hidden\nnamespace Demo\n"
            "def SampleGate : Prop := And helper hiddenObject\n"
            "theorem closeSampleProof : SampleGate := by exact And.intro trivial trivial\n"
            "end Demo\n",
        )
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        build_report, _, _ = entity_build_target(self.paths, "ENT-SAMPLE")
        self.assertTrue(
            any("unregistered semantic dependencies" in row for row in build_report.errors),
            build_report.errors,
        )

    def test_close_producer_cannot_add_a_hidden_proof_hypothesis(self) -> None:
        entry_path = self.root / "lean" / "ProofEngineGates" / "sample" / "Entry.lean"
        write(
            entry_path,
            "import Demo.A\nnamespace Demo\ndef SampleGate : Prop := helper\n"
            "theorem closeSampleProof (_hidden : helper) : SampleGate := by trivial\nend Demo\n",
        )
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        build_report, _, _ = entity_build_target(self.paths, "ENT-SAMPLE")
        self.assertTrue(
            any("binder telescope differs" in row for row in build_report.errors),
            build_report.errors,
        )

    def test_recipe_output_type_must_resolve_to_a_real_declaration(self) -> None:
        manifest_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["proof_contract"]["recipe"][0]["output_type"] = "Demo.DoesNotExist"
        write_entity_manifest(manifest_path, manifest)
        with self.assertRaisesRegex(Exception, "output_type names no Lean declaration"):
            freeze_lean_plan(self.paths, ["ENT-SAMPLE"])

    def test_short_namespaced_lean_transformation_is_concrete(self) -> None:
        manifest_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["proof_contract"]["recipe"][0]["transformation"] = (
            "Finset.sum_nonneg"
        )
        write_entity_manifest(manifest_path, manifest)
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])

    def test_short_unqualified_transformation_remains_vague(self) -> None:
        manifest_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["proof_contract"]["recipe"][0]["transformation"] = "sum_nonneg"
        write_entity_manifest(manifest_path, manifest)
        with self.assertRaisesRegex(Exception, "concrete transformation"):
            freeze_lean_plan(self.paths, ["ENT-SAMPLE"])

    def test_vague_same_name_variable_binding_is_not_executable(self) -> None:
        manifest_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["proof_contract"]["recipe"][0]["bindings"][0]["instantiation"] = (
            "instantiate every variable with the identically named variable"
        )
        write_entity_manifest(manifest_path, manifest)
        with self.assertRaisesRegex(Exception, "non-executable variable binding"):
            freeze_lean_plan(self.paths, ["ENT-SAMPLE"])

    def test_producer_theorem_ending_in_gate_is_valid_assembly_basis(self) -> None:
        producer_path = self.root / "lean" / "Demo" / "Producer.lean"
        producer_block = (
            "theorem exactOutputGate : helper := by trivial\nend Demo\n"
        )
        write(
            producer_path,
            "import Demo.A\nnamespace Demo\n" + producer_block,
        )
        entry_path = self.root / "lean" / "ProofEngineGates" / "sample" / "Entry.lean"
        write(
            entry_path,
            "import Demo.A\nimport Demo.Producer\nnamespace Demo\n"
            "def SampleGate : Prop := helper\n"
            "theorem closeSampleProof : SampleGate := by exact exactOutputGate\nend Demo\n",
        )
        manifest_path = entry_path.parent / "gate.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["assembly_basis"] = [
            {
                "declaration": "Demo.exactOutputGate",
                "role": "the premise-free theorem producing the exact output proposition",
                "check_id": None,
                "declaration_sha256": sha256_bytes(producer_block.encode("utf-8")),
                "component_ids": ["SEM-DEMO-HELPER"],
            }
        ]
        recipe = manifest["proof_contract"]["recipe"][0]
        recipe["uses"] = ["basis:Demo.exactOutputGate"]
        recipe["bindings"] = [
            {
                "source": "basis:Demo.exactOutputGate",
                "role": "the theorem producing the exact output proposition",
                "instantiation": "use Demo.exactOutputGate without parameters",
            }
        ]
        write_entity_manifest(manifest_path, manifest)
        report = freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        self.assertFalse(report.errors)

    def test_plan_can_freeze_before_any_gate_lean_source_exists(self) -> None:
        (self.root / "lean" / "ProofEngineGates" / "sample" / "Entry.lean").unlink()
        write(
            self.root / "lean" / "ProofEngineGates" / "sample" / "WORKCARD.md",
            "# Exact target\n\n```lean\ndef SampleGate : Prop := helper\n```\n",
        )
        write(
            self.root / "lean" / "Demo" / "Main.lean",
            "import Demo.A\nnamespace Demo\ntheorem main : helper := by trivial\nend Demo\n",
        )
        report = freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        entity = report.payload["semantic_entities"][0]
        self.assertFalse(entity["materialized"])
        self.assertTrue(entity["actionable"])
        self.assertFalse(entity["execution_ready"])
        self.assertEqual(entity["lifecycle_phase"], "kernelization-ready")

    def test_unmaterialized_atomic_gate_requires_exact_workcard_signature(self) -> None:
        (self.root / "lean" / "ProofEngineGates" / "sample" / "Entry.lean").unlink()
        write(
            self.root / "lean" / "Demo" / "Main.lean",
            "import Demo.A\nnamespace Demo\ntheorem main : helper := by trivial\nend Demo\n",
        )

        with self.assertRaisesRegex(
            Exception,
            "requires WORKCARD.md with a fenced exact Lean Gate declaration",
        ):
            freeze_lean_plan(self.paths, ["ENT-SAMPLE"])

    def test_unmaterialized_composite_freezes_exact_workcard_signature(self) -> None:
        sample_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        sample = json.loads(sample_path.read_text(encoding="utf-8"))
        dependency = json.loads(json.dumps(sample))
        dependency["entity_id"] = "ENT-DEPENDENCY"
        dependency["canonical_name"] = "exact materialized dependency"
        dependency["mathematical_definition"]["statement"] = (
            "The conjunction of two copies of the exact sample proposition is true."
        )
        dependency["mathematical_definition"]["semantic_profile"]["object"] = (
            "the ordered conjunction of two canonical sample propositions"
        )
        dependency["lean_contract"] = {
            "entry_module": "ProofEngineGates.dependency.Entry",
            "gate_declaration": "Demo.DependencyGate",
            "close_declaration": "Demo.closeDependencyProof",
        }
        dependency["proof_contract"]["recipe"][0]["produces"] = (
            "Demo.closeDependencyProof"
        )
        dependency["proof_contract"]["recipe"][0]["output_type"] = (
            "Demo.DependencyGate"
        )
        dependency_path = (
            self.root / "lean" / "ProofEngineGates" / "dependency" / "gate.json"
        )
        dependency_path.parent.mkdir(parents=True)
        write_entity_manifest(dependency_path, dependency)
        write(
            dependency_path.parent / "Entry.lean",
            "import Demo.A\nnamespace Demo\ndef DependencyGate : Prop := helper ∧ helper\n"
            "theorem closeDependencyProof : DependencyGate := by constructor <;> trivial\n"
            "end Demo\n",
        )

        sample["gate_kind"] = "composite"
        sample["dependencies"] = [
            {
                "entity_id": "ENT-DEPENDENCY",
                "role": "supplies the exact materialized child proposition",
                "reference_id": "REF-SAMPLE",
            }
        ]
        recipe = sample["proof_contract"]["recipe"][0]
        recipe["uses"] = ["basis:Demo.helper", "entity:ENT-DEPENDENCY"]
        recipe["bindings"].append(
            {
                "source": "entity:ENT-DEPENDENCY",
                "role": "the exact child used by the mechanical composite",
                "instantiation": "consume Demo.closeDependencyProof without parameters",
            }
        )
        recipe["bindings"] = sorted(recipe["bindings"], key=lambda row: row["source"])
        write_entity_manifest(sample_path, sample)
        (sample_path.parent / "Entry.lean").unlink()
        write(
            sample_path.parent / "WORKCARD.md",
            "# Exact composite target\n\n```lean\n"
            "def SampleGate : Prop := helper\n```\n",
        )

        report = freeze_lean_plan(self.paths, ["ENT-SAMPLE"])

        self.assertFalse(report.errors, report.errors)
        entity = next(
            row
            for row in report.payload["semantic_entities"]
            if row["entity_id"] == "ENT-SAMPLE"
        )
        self.assertEqual(entity["gate_kind"], "composite")
        self.assertFalse(entity["materialized"])
        self.assertEqual(
            entity["exact_target_signature_artifact"]["path"],
            "lean/ProofEngineGates/sample/WORKCARD.md",
        )
        lock = json.loads(
            (self.root / ".proof-engine" / "data" / "lean-plan-lock.json")
            .read_text(encoding="utf-8")
        )
        self.assertIsInstance(
            lock["entity_contracts"]["ENT-SAMPLE"]["exact_target_signature_artifact"],
            dict,
        )

    def test_plan_freeze_precedes_optimization_cleanup_but_build_does_not(self) -> None:
        entry_path = self.root / "lean" / "ProofEngineGates" / "sample" / "Entry.lean"
        write(
            entry_path,
            "import Demo.A\nnamespace Demo\ndef SampleGate : Prop := helper\n"
            "theorem closeSampleProof : SampleGate := by\n"
            "  unfold helper\n  unfold helper\n  trivial\nend Demo\n",
        )
        report = freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        self.assertTrue(
            any("syntax optimization violation" in row for row in report.errors)
        )
        build_report, _, _ = entity_build_target(self.paths, "ENT-SAMPLE")
        self.assertTrue(
            any("optimization violation" in row for row in build_report.errors)
        )

    def test_expansion_gate_is_frozen_but_never_actionable_or_buildable(self) -> None:
        manifest_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        components_path = self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
        components = json.loads(components_path.read_text(encoding="utf-8"))
        components["components"] = [
            row for row in components["components"] if row["id"] != "SEM-DEMO-HELPER"
        ]
        components["components"].append(
            {
                "id": "SEM-PAPER-SAMPLE",
                "evidence_kind": "reference-definition",
                "reference_id": "REF-SAMPLE",
                "definition": "The exact sample proposition as stated in the pinned paper span.",
                "roles": ["normalization", "object", "scope"],
            }
        )
        components_path.write_bytes(canonical_bytes(components))
        manifest["gate_kind"] = "expansion"
        manifest["mathematical_definition"]["semantic_profile"]["component_ids"] = {
            "object": "SEM-PAPER-SAMPLE",
            "scope": "SEM-PAPER-SAMPLE",
            "normalization": "SEM-PAPER-SAMPLE",
        }
        manifest["assembly_basis"] = []
        manifest["proof_contract"]["decomposition_complete"] = False
        manifest["proof_contract"].pop("recipe")
        manifest["expansion_contract"] = {
            "completion_rule": (
                "Replace this node by a composite gate only after every paper action "
                "below has a frozen semantic child and a mechanical assembly recipe."
            ),
            "unresolved_actions": [
                {
                    "id": "EXPAND-1",
                    "question": "Identify the exact library declaration that proves the sample proposition.",
                    "reference_id": "REF-SAMPLE",
                    "expected_children": "one atomic gate for the exact sample proposition",
                    "completion_evidence": "a child manifest with a pinned declaration and structured recipe",
                },
                {
                    "id": "EXPAND-2",
                    "question": "Pin the exact normalization used by the sample proposition.",
                    "reference_id": "REF-SAMPLE",
                    "expected_children": "one atomic normalization gate",
                    "completion_evidence": "a child workcard with an exact Gate signature",
                }
            ],
        }
        write_entity_manifest(manifest_path, manifest)
        (manifest_path.parent / "Entry.lean").unlink()
        write(
            self.root / "lean" / "Demo" / "Main.lean",
            "import Demo.A\nnamespace Demo\ntheorem main : helper := by trivial\nend Demo\n",
        )
        report = freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        entity = report.payload["semantic_entities"][0]
        self.assertTrue(entity["expansion_required"])
        self.assertEqual(entity["lifecycle_phase"], "expansion-unresolved")
        self.assertFalse(entity["actionable"])
        with self.assertRaisesRegex(Exception, "requires expansion"):
            entity_build_target(self.paths, "ENT-SAMPLE")
        claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            action_id="EXPAND-1",
            agent_id="first-expansion-owner",
            mode="expansion",
        )
        coverage = lean_work_coverage(self.paths)
        covered = next(
            row for row in coverage["entities"] if row["entity_id"] == "ENT-SAMPLE"
        )
        self.assertEqual(covered["coverage_state"], "partially-claimed")
        self.assertEqual(covered["decomposition_phase"], "unresolved-expansion")
        self.assertEqual(covered["claimed_action_ids"], ["EXPAND-1"])
        self.assertEqual(covered["unclaimed_action_ids"], ["EXPAND-2"])
        self.assertEqual(
            coverage["summary"]["unclaimed_expansion_action_count"], 1
        )
        self.assertEqual(
            coverage["summary"]["root_reachable_expansion_entity_count"], 1
        )
        self.assertEqual(
            coverage["summary"]["claimed_root_reachable_expansion_entity_count"], 1
        )
        self.assertEqual(coverage["progress"]["root"]["expansions"]["required"], 1)
        self.assertEqual(coverage["progress"]["root"]["expansions"]["active"], 1)
        self.assertEqual(coverage["progress"]["root"]["expansions"]["unclaimed"], 0)
        self.assertEqual(
            coverage["progress"]["root"]["expansions"][
                "raw_expansion_manifest_count"
            ],
            1,
        )
        self.assertEqual(coverage["progress"]["root"]["active_claim_records"], 1)
        self.assertEqual(
            coverage["progress"]["root"]["effectively_claimed_entities"], 1
        )
        self.assertEqual(
            coverage["summary"]["root_reachable_recursive_expansion_count"], 1
        )
        self.assertEqual(
            coverage["summary"]["root_reachable_parent_wiring_required_count"], 0
        )
        self.assertFalse(
            coverage["summary"]["all_root_reachable_expansions_decomposed"]
        )

        # A paper/interface gap is still recursive decomposition even when an
        # older manifest omitted named unresolved_actions.  Explicit but
        # incomplete expected children must never be misreported as mere
        # mechanical parent-wiring debt.
        live = json.loads(manifest_path.read_text(encoding="utf-8"))
        live["expansion_contract"].pop("unresolved_actions")
        live["expansion_contract"]["first_interface_gap"] = (
            "The exact source-carrier transport has no registered child yet."
        )
        live["expansion_contract"]["expected_children"] = ["ENT-FUTURE-TRANSPORT"]
        manifest_path.write_bytes(canonical_bytes(live))
        gap_coverage = lean_work_coverage(self.paths)
        gap_row = next(
            row for row in gap_coverage["entities"] if row["entity_id"] == "ENT-SAMPLE"
        )
        self.assertEqual(gap_row["decomposition_phase"], "unresolved-expansion")
        self.assertEqual(
            gap_row["missing_expected_child_ids"], ["ENT-FUTURE-TRANSPORT"]
        )
        # The manifest remains unresolved expansion work. Contract-snapshot
        # age is reported separately as tool metadata and does not erase the
        # mathematical decomposition obligation from progress accounting.
        self.assertEqual(gap_row["tool_metadata_state"], "contract-snapshot-stale")
        self.assertEqual(
            gap_coverage["summary"]["root_reachable_expansion_entity_count"], 1
        )
        self.assertEqual(
            gap_coverage["summary"][
                "raw_root_reachable_expansion_manifest_entity_count"
            ],
            1,
        )
        self.assertEqual(
            gap_coverage["progress"]["root"]["expansions"]["required"], 1
        )
        self.assertEqual(
            gap_coverage["progress"]["root"]["expansions"][
                "raw_expansion_manifest_count"
            ],
            1,
        )

    def test_completed_composite_keeps_owner_on_dependency_corridor(self) -> None:
        root_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        original = json.loads(root_path.read_text(encoding="utf-8"))
        child = json.loads(json.dumps(original))
        child["entity_id"] = "ENT-DEPENDENCY"
        child["canonical_name"] = "exact decomposition dependency"
        child["mathematical_definition"]["statement"] = (
            "The exact decomposition dependency proposition is true."
        )
        child["mathematical_definition"]["semantic_profile"]["object"] = (
            "the exact decomposition dependency proposition"
        )
        child["lean_contract"] = {
            "entry_module": "ProofEngineGates.dependency.Entry",
            "gate_declaration": "Demo.DependencyGate",
            "close_declaration": "Demo.closeDependencyProof",
        }
        child["proof_contract"]["recipe"][0]["produces"] = "Demo.closeDependencyProof"
        child["proof_contract"]["recipe"][0]["output_type"] = "Demo.DependencyGate"
        child_path = self.root / "lean" / "ProofEngineGates" / "dependency" / "gate.json"
        child_path.parent.mkdir(parents=True)
        write_entity_manifest(child_path, child)
        write(
            child_path.parent / "Entry.lean",
            "import Demo.A\nnamespace Demo\ndef DependencyGate : Prop := helper\n"
            "theorem closeDependencyProof : DependencyGate := by trivial\nend Demo\n",
        )

        root = json.loads(json.dumps(original))
        root["gate_kind"] = "expansion"
        root["assembly_basis"] = []
        root["dependencies"] = [
            {
                "entity_id": "ENT-DEPENDENCY",
                "role": "supplies the exact already exposed semantic child",
                "reference_id": "REF-SAMPLE",
            }
        ]
        root["proof_contract"]["decomposition_complete"] = False
        root["proof_contract"].pop("recipe")
        root.pop("adversarial_atomicity_attestation", None)
        root["expansion_contract"] = {
            "completion_rule": "Freeze the exact child and the mechanical parent assembly.",
            "unresolved_actions": [
                {
                    "id": "EXPAND-ASSEMBLY",
                    "question": "How does the exact child assemble the parent proposition?",
                    "reference_id": "REF-SAMPLE",
                    "expected_children": "the exact dependency gate already listed",
                    "completion_evidence": "a typed child binding and mechanical recipe",
                }
            ],
        }
        root_path.write_bytes(canonical_bytes(root))
        (root_path.parent / "Entry.lean").unlink()
        write(
            root_path.parent / "WORKCARD.md",
            "# Exact target\n\n```lean\ndef SampleGate : Prop := helper\n```\n",
        )
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="decomposition-owner",
            mode="decomposition",
            decomposition_entity_prefixes=["ENT-SAMPLE"],
            decomposition_folder_prefixes=["lean/ProofEngineGates/sample"],
        )

        # The child is sealed outside this decomposition ownership scope.  A
        # concurrent edit below that already frozen dependency must not block
        # the parent's scoped completion; the child will fail closed when it
        # is selected for its own reconcile/claim.
        ambient_child = json.loads(child_path.read_text(encoding="utf-8"))
        ambient_child["dependencies"] = [
            {
                "entity_id": "ENT-Z-AMBIENT",
                "role": "ambient unsorted dependency",
                "reference_id": "REF-SAMPLE",
            },
            {
                "entity_id": "ENT-A-AMBIENT",
                "role": "ambient unsorted dependency",
                "reference_id": "REF-SAMPLE",
            },
        ]
        child_path.write_bytes(canonical_bytes(ambient_child))

        live = json.loads(root_path.read_text(encoding="utf-8"))
        live["assembly_basis"] = original["assembly_basis"]
        live["proof_contract"]["decomposition_complete"] = True
        live["proof_contract"]["recipe"] = [
            {
                **original["proof_contract"]["recipe"][0],
                "uses": ["basis:Demo.helper", "entity:ENT-DEPENDENCY"],
                "bindings": sorted(
                    [
                        *original["proof_contract"]["recipe"][0]["bindings"],
                        {
                            "source": "entity:ENT-DEPENDENCY",
                            "role": "the exact child proposition",
                            "instantiation": "consume Demo.closeDependencyProof without parameters",
                        },
                    ],
                    key=lambda row: row["source"],
                ),
            }
        ]
        root_path.write_bytes(canonical_bytes(live))

        result = complete_lean_entity_decomposition(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="decomposition-owner",
            to_kind="composite",
        )

        transitioned = json.loads(root_path.read_text(encoding="utf-8"))
        self.assertEqual(transitioned["gate_kind"], "composite")
        self.assertNotIn("expansion_contract", transitioned)
        self.assertNotIn("adversarial_atomicity_attestation", transitioned)
        self.assertEqual(result["lifecycle_phase"], "decomposed-open")
        self.assertTrue(result["claim_released"])
        self.assertEqual(result["owner_advanced_mode"], "context-continuation")
        claims = json.loads(
            (self.root / ".proof-engine" / "data" / "lean-entity-claims.json").read_text(
                encoding="utf-8"
            )
        )
        self.assertNotIn("ENT-SAMPLE", claims["claims"])
        statuses = json.loads(
            (self.root / ".proof-engine" / "data" / "lean-entity-status.json").read_text(
                encoding="utf-8"
            )
        )
        continuity = statuses["entities"]["ENT-SAMPLE"]["owner_continuity"]
        self.assertEqual(
            continuity["phase"], "decomposition-awaiting-delegated-children"
        )
        self.assertEqual(
            continuity["owner_agent_id"], "decomposition-owner"
        )
        self.assertEqual(continuity["owned_subtree_entity_ids"], ["ENT-DEPENDENCY"])
        coverage = lean_work_coverage(self.paths)
        row = next(
            item for item in coverage["entities"] if item["entity_id"] == "ENT-SAMPLE"
        )
        self.assertEqual(row["lifecycle_phase"], "decomposed-open")
        self.assertEqual(row["decomposition_phase"], "decomposed")
        self.assertTrue(
            coverage["summary"]["all_root_reachable_expansions_decomposed"]
        )

    def test_claimed_parent_wiring_records_recipe_and_transitions(self) -> None:
        root_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        original = json.loads(root_path.read_text(encoding="utf-8"))
        child = json.loads(json.dumps(original))
        child["entity_id"] = "ENT-WIRED-CHILD"
        child["canonical_name"] = "explicit wired child"
        child["mathematical_definition"]["statement"] = (
            "The separately named exact wired child proposition is true."
        )
        child["mathematical_definition"]["semantic_profile"]["object"] = (
            "the separately named exact wired child proposition"
        )
        child["lean_contract"] = {
            "entry_module": "ProofEngineGates.wired-child.Entry",
            "gate_declaration": "Demo.WiredChildGate",
            "close_declaration": "Demo.closeWiredChild",
        }
        child["proof_contract"]["recipe"][0]["produces"] = "Demo.closeWiredChild"
        child["proof_contract"]["recipe"][0]["output_type"] = "Demo.WiredChildGate"
        child_path = self.root / "lean" / "ProofEngineGates" / "wired-child" / "gate.json"
        child_path.parent.mkdir(parents=True)
        write_entity_manifest(child_path, child)
        write(
            child_path.parent / "Entry.lean",
            "import Demo.A\nnamespace Demo\ndef WiredChildGate : Prop := helper\n"
            "theorem closeWiredChild : WiredChildGate := by trivial\nend Demo\n",
        )

        root = json.loads(json.dumps(original))
        root["gate_kind"] = "expansion"
        root["assembly_basis"] = []
        root["dependencies"] = [
            {
                "entity_id": "ENT-WIRED-CHILD",
                "role": "supply the exact child proposition on the identical sample telescope",
                "reference_id": "REF-SAMPLE",
            }
        ]
        root["proof_contract"]["decomposition_complete"] = False
        root["proof_contract"]["acceptance"] = (
            "Apply only the exact wired child on the identical sample variables and "
            "normalization, then return the definitionally identical target proposition."
        )
        root["mathematical_definition"]["semantic_profile"]["component_ids"] = {
            "object": "SEM-WIRING-OUTPUT",
            "scope": "SEM-WIRING-OUTPUT",
            "normalization": "SEM-WIRING-OUTPUT",
        }
        root["proof_contract"].pop("recipe")
        root.pop("adversarial_atomicity_attestation", None)
        root["expansion_contract"] = {
            "completion_rule": (
                "Apply the exact child on the identical sample telescope and return its "
                "definitionally identical proposition without changing normalization."
            ),
            "unresolved_actions": [
                {
                    "id": "EXPAND-WIRING",
                    "question": "Record the already explicit child assembly as a structured recipe.",
                    "reference_id": "REF-SAMPLE",
                    "expected_children": "ENT-WIRED-CHILD",
                    "completion_evidence": "the exact WORKCARD plus a mechanical composite recipe",
                }
            ],
        }
        root_path.write_bytes(canonical_bytes(root))
        (root_path.parent / "Entry.lean").unlink()
        write(
            root_path.parent / "WORKCARD.md",
            "# Exact target\n\n```lean\ndef SampleGate : Prop := helper\n```\n",
        )
        write(
            root_path.parent / "component-payload.json",
            json.dumps(
                {
                "schema_version": 1,
                "components": [
                    {
                        "id": "SEM-WIRING-OUTPUT",
                        "evidence_kind": "gate-output-definition",
                        "producer_entity_id": "ENT-SAMPLE",
                        "planned_declaration": "Demo.SampleGate",
                        "reference_id": "REF-SAMPLE",
                        "definition": (
                            "The reviewed exact sample output proposition named by the Gate."
                        ),
                        "roles": ["normalization", "object", "scope"],
                    }
                ],
                },
                indent=2,
            )
            + "\n\n\n",
        )
        components_path = (
            self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
        )
        components = json.loads(components_path.read_text(encoding="utf-8"))
        components["components"].append(
            {
                "id": "SEM-WIRING-OUTPUT",
                "evidence_kind": "gate-output-definition",
                "producer_entity_id": "ENT-SAMPLE",
                "planned_declaration": "Demo.closeSampleProof",
                "reference_id": "REF-SAMPLE",
                "definition": (
                    "The same reviewed sample output proposition, described by its close theorem."
                ),
                "roles": ["normalization", "object", "scope"],
            }
        )
        components["components"].sort(key=lambda row: row["id"])
        components_path.write_bytes(canonical_bytes(components))
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        repaired = json.loads(root_path.read_text(encoding="utf-8"))
        repaired["mathematical_definition"]["statement"] = (
            "The reviewed live sample parent is exactly the explicit wired child proposition."
        )
        root_path.write_bytes(canonical_bytes(repaired))
        components = json.loads(components_path.read_text(encoding="utf-8"))
        components["components"] = [
            row for row in components["components"] if row["id"] != "SEM-DEMO-HELPER"
        ]
        components_path.write_bytes(canonical_bytes(components))
        claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="wiring-owner",
            mode="decomposition",
            decomposition_entity_prefixes=["ENT-SAMPLE"],
            decomposition_folder_prefixes=["lean/ProofEngineGates/sample"],
            rebase_live_decomposition_contract=True,
        )
        # Child implementation metadata may still be invalid/open. That is a
        # dependency blocker for later kernelization, not a reason to keep the
        # exact parent decomposition in expansion state.
        invalid_child = json.loads(child_path.read_text(encoding="utf-8"))
        invalid_child["gate_kind"] = "existing-producer"
        invalid_child.pop("existing_producer", None)
        invalid_child.pop("adversarial_atomicity_attestation", None)
        child_path.write_bytes(canonical_bytes(invalid_child))
        result = complete_lean_parent_wiring(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="wiring-owner",
            resolve_listed_actions=True,
        )

        transitioned = json.loads(root_path.read_text(encoding="utf-8"))
        payload = load_json_stable(root_path.parent / "component-payload.json")
        self.assertEqual(payload["schema_version"], 1)
        self.assertEqual(
            [row["id"] for row in payload["components"]],
            ["SEM-WIRING-OUTPUT"],
        )
        self.assertEqual(transitioned["gate_kind"], "composite")
        self.assertTrue(transitioned["proof_contract"]["decomposition_complete"])
        self.assertEqual(
            transitioned["proof_contract"]["recipe"][0]["uses"],
            ["entity:ENT-WIRED-CHILD"],
        )
        self.assertTrue(result["mechanical_parent_wiring_recorded"])
        self.assertEqual(result["resolved_expansion_action_ids"], ["EXPAND-WIRING"])
        self.assertEqual(
            transitioned["proof_contract"]["resolved_expansion_actions"][0][
                "expected_child_entity_ids"
            ],
            ["ENT-WIRED-CHILD"],
        )
        coverage = lean_work_coverage(self.paths)
        row = next(
            item for item in coverage["entities"] if item["entity_id"] == "ENT-SAMPLE"
        )
        self.assertEqual(row["decomposition_phase"], "decomposed")

    def test_focused_build_surfaces_but_does_not_block_on_ambient_lifecycle_drift(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        sample_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        ambient = json.loads(sample_path.read_text(encoding="utf-8"))
        ambient["entity_id"] = "ENT-AMBIENT-STALE"
        ambient["canonical_name"] = "ambient stale expansion"
        ambient["gate_kind"] = "expansion"
        ambient["proof_contract"]["decomposition_complete"] = True
        ambient_path = (
            self.root / "lean" / "ProofEngineGates" / "ambient-stale" / "gate.json"
        )
        ambient_path.parent.mkdir(parents=True)
        ambient_path.write_bytes(canonical_bytes(ambient))

        report, _, _ = entity_build_target(self.paths, "ENT-SAMPLE")

        self.assertFalse(report.errors, report.errors)
        self.assertTrue(
            any(
                "AMBIENT Lean gate lifecycle violation" in warning
                and "decomposition_complete=true" in warning
                for warning in report.warnings
            ),
            report.warnings,
        )

    def test_focused_build_ignores_missing_frozen_manifest_outside_claim_closure(self) -> None:
        sample_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        ambient = json.loads(sample_path.read_text(encoding="utf-8"))
        ambient["entity_id"] = "ENT-AMBIENT-ROOT"
        ambient["canonical_name"] = "independent ambient root"
        ambient["gate_kind"] = "expansion"
        ambient["mathematical_definition"]["statement"] = (
            "An independent ambient root remains to be decomposed."
        )
        ambient["mathematical_definition"]["semantic_profile"]["object"] = (
            "independent ambient root object"
        )
        ambient["lean_contract"]["entry_module"] = (
            "ProofEngineGates.ambient-root.Entry"
        )
        ambient["lean_contract"]["gate_declaration"] = "Demo.AmbientRootGate"
        ambient["lean_contract"]["close_declaration"] = "Demo.closeAmbientRoot"
        ambient["proof_contract"]["decomposition_complete"] = False
        ambient["proof_contract"].pop("recipe", None)
        ambient["assembly_basis"] = []
        ambient.pop("adversarial_atomicity_attestation", None)
        ambient["expansion_contract"] = {
            "completion_rule": "Decompose the independent ambient root into exact children.",
            "unresolved_actions": [
                {
                    "id": "EXPAND-AMBIENT",
                    "question": "Which exact child closes the independent ambient root?",
                    "reference_id": "REF-SAMPLE",
                    "expected_children": "one exact semantic child gate",
                    "completion_evidence": "a pinned child contract and mechanical assembly",
                }
            ],
        }
        ambient_path = (
            self.root / "lean" / "ProofEngineGates" / "ambient-root" / "gate.json"
        )
        ambient_path.parent.mkdir(parents=True)
        write_entity_manifest(ambient_path, ambient)
        freeze_lean_plan(self.paths, ["ENT-AMBIENT-ROOT", "ENT-SAMPLE"])
        claim = claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="focused-worker",
            mode="kernelization",
        )
        ambient_path.unlink()

        report, entity, _ = entity_build_target(
            self.paths,
            "ENT-SAMPLE",
            claim_scope_snapshot=claim["scope_snapshot"],
        )

        self.assertEqual(entity["entity_id"], "ENT-SAMPLE")
        self.assertFalse(report.errors, report.errors)

    def test_focused_build_ignores_missing_frozen_entry_outside_claim_closure(self) -> None:
        sample_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        ambient = json.loads(sample_path.read_text(encoding="utf-8"))
        ambient["entity_id"] = "ENT-AMBIENT-ROOT"
        ambient["canonical_name"] = "independent materialized ambient root"
        ambient["mathematical_definition"]["statement"] = (
            "The independent ambient proposition is true."
        )
        ambient["mathematical_definition"]["semantic_profile"]["object"] = (
            "independent ambient proposition"
        )
        ambient["lean_contract"] = {
            "entry_module": "ProofEngineGates.ambient-root.Entry",
            "gate_declaration": "Demo.AmbientRootGate",
            "close_declaration": "Demo.closeAmbientRoot",
        }
        ambient["proof_contract"]["acceptance"] = (
            "Prove Demo.AmbientRootGate from Demo.helper."
        )
        ambient["proof_contract"]["recipe"][0]["output"] = (
            "a proof term inhabiting the independent ambient gate"
        )
        ambient["proof_contract"]["recipe"][0]["output_type"] = (
            "Demo.AmbientRootGate"
        )
        ambient["proof_contract"]["recipe"][0]["produces"] = (
            "Demo.closeAmbientRoot"
        )
        ambient_path = (
            self.root / "lean" / "ProofEngineGates" / "ambient-root" / "gate.json"
        )
        ambient_path.parent.mkdir(parents=True)
        ambient_entry = ambient_path.parent / "Entry.lean"
        write(
            ambient_entry,
            "import Demo.A\nnamespace Demo\ndef AmbientRootGate : Prop := helper\n"
            "theorem closeAmbientRoot : AmbientRootGate := by trivial\nend Demo\n",
        )
        write_entity_manifest(ambient_path, ambient)
        main_path = self.root / "lean" / "Demo" / "Main.lean"
        main_path.write_text(
            main_path.read_text(encoding="utf-8").replace(
                "import ProofEngineGates.sample.Entry\n",
                "import ProofEngineGates.sample.Entry\n"
                "import ProofEngineGates.ambient-root.Entry\n",
            ),
            encoding="utf-8",
        )
        freeze_lean_plan(self.paths, ["ENT-AMBIENT-ROOT", "ENT-SAMPLE"])
        claim = claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="focused-worker",
            mode="kernelization",
        )
        ambient_entry.unlink()

        report, entity, _ = entity_build_target(
            self.paths,
            "ENT-SAMPLE",
            claim_scope_snapshot=claim["scope_snapshot"],
        )

        self.assertEqual(entity["entity_id"], "ENT-SAMPLE")
        self.assertFalse(report.errors, report.errors)

    def test_proof_closure_proposal_is_parser_backed_and_read_only(self) -> None:
        write(
            self.root / "lean" / "Demo" / "B.lean",
            "import Demo.A\nnamespace Demo\n"
            "theorem externalImpl : helper := by trivial\nend Demo\n",
        )
        entry = self.root / "lean" / "ProofEngineGates" / "sample" / "Entry.lean"
        entry.write_text(
            "import Demo.A\nimport Demo.B\nnamespace Demo\n"
            "def SampleGate : Prop := helper\n"
            "theorem closeSampleProof : SampleGate := by\n"
            "  exact externalImpl\nend Demo\n",
            encoding="utf-8",
        )
        frozen = freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        frozen_entity = frozen.payload["semantic_entities"][0]
        indexed = {
            row["declaration"]: row
            for row in frozen_entity["existing_evidence_candidates"]
        }
        self.assertIn("Demo.externalImpl", indexed)
        self.assertEqual(
            indexed["Demo.externalImpl"]["matched_component_ids"],
            ["SEM-DEMO-HELPER"],
        )
        self.assertEqual(
            main(
                [
                    "--project",
                    str(self.root),
                    "lean",
                    "evidence",
                    "candidates",
                    "--entity",
                    "ENT-SAMPLE",
                ]
            ),
            0,
        )
        claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="proof-closure-reviewer",
            mode="kernelization",
        )
        manifest_path = (
            self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        )
        before = manifest_path.read_bytes()

        proposal = propose_lean_proof_closure(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="proof-closure-reviewer",
        )

        self.assertEqual(proposal["unplanned_external_dependency_count"], 1)
        candidate = proposal["candidates"][0]
        self.assertEqual(candidate["declaration"], "Demo.externalImpl")
        self.assertEqual(
            candidate["signature_component_ids"], ["SEM-DEMO-HELPER"]
        )
        self.assertEqual(
            candidate["proposed_assembly_basis"]["declaration_sha256"],
            candidate["declaration_sha256"],
        )
        self.assertEqual(len(candidate["declaration_sha256"]), 64)
        self.assertIsNone(candidate["proposed_assembly_basis"]["role"])
        self.assertTrue(proposal["review_contract"]["proposal_is_read_only"])
        self.assertEqual(manifest_path.read_bytes(), before)
        output = self.root / ".proof-engine" / "generated" / "review.json"
        self.assertEqual(
            main(
                [
                    "--project",
                    str(self.root),
                    "lean",
                    "contract",
                    "propose-proof-closure",
                    "--entity",
                    "ENT-SAMPLE",
                    "--agent-id",
                    "proof-closure-reviewer",
                    "--output",
                    ".proof-engine/generated/review.json",
                ]
            ),
            0,
        )
        generated = json.loads(output.read_text(encoding="utf-8"))
        self.assertEqual(generated["candidates"][0]["declaration"], "Demo.externalImpl")

    def test_reference_component_cannot_make_an_atomic_gate_executable(self) -> None:
        components_path = self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
        components = json.loads(components_path.read_text(encoding="utf-8"))
        components["components"].append(
            {
                "id": "SEM-PAPER-SAMPLE",
                "evidence_kind": "reference-definition",
                "reference_id": "REF-SAMPLE",
                "definition": "The exact sample proposition as stated in the pinned paper span.",
                "roles": ["normalization", "object", "scope"],
            }
        )
        components_path.write_bytes(canonical_bytes(components))
        manifest_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["mathematical_definition"]["semantic_profile"]["component_ids"] = {
            "object": "SEM-PAPER-SAMPLE",
            "scope": "SEM-PAPER-SAMPLE",
            "normalization": "SEM-PAPER-SAMPLE",
        }
        write_entity_manifest(manifest_path, manifest)
        with self.assertRaisesRegex(Exception, "cannot use reference-only semantic component"):
            freeze_lean_plan(self.paths, ["ENT-SAMPLE"])

    def test_partial_expansion_retains_known_child_without_becoming_buildable(self) -> None:
        root_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        root = json.loads(root_path.read_text(encoding="utf-8"))
        known_block = "def knownChildObject : Prop := helper\nend Demo\n"
        write(
            self.root / "lean" / "Demo" / "Known.lean",
            "import Demo.A\nnamespace Demo\n" + known_block,
        )
        components_path = self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
        components = json.loads(components_path.read_text(encoding="utf-8"))
        components["components"].append(
            {
                "id": "SEM-DEMO-KNOWN-CHILD",
                "evidence_kind": "lean-definition",
                "declaration": "Demo.knownChildObject",
                "declaration_sha256": sha256_bytes(known_block.encode("utf-8")),
                "definition": "The exact known child proposition already exposed by decomposition.",
                "roles": ["normalization", "object", "scope"],
            }
        )
        components_path.write_bytes(canonical_bytes(components))
        child = json.loads(json.dumps(root))
        child["entity_id"] = "ENT-KNOWN-CHILD"
        child["canonical_name"] = "known child of a partially expanded parent"
        child["mathematical_definition"]["statement"] = "The exact known child proposition is true."
        child["mathematical_definition"]["semantic_profile"]["object"] = "known child proposition"
        child["mathematical_definition"]["semantic_profile"]["component_ids"] = {
            "object": "SEM-DEMO-KNOWN-CHILD",
            "scope": "SEM-DEMO-KNOWN-CHILD",
            "normalization": "SEM-DEMO-KNOWN-CHILD",
        }
        child["lean_contract"] = {
            "entry_module": "ProofEngineGates.knownChild.Entry",
            "gate_declaration": "Demo.KnownChildGate",
            "close_declaration": "Demo.closeKnownChildProof",
        }
        child["proof_contract"]["recipe"][0]["output_type"] = "Demo.KnownChildGate"
        child["proof_contract"]["recipe"][0]["produces"] = "Demo.closeKnownChildProof"
        child["proof_contract"]["recipe"][0]["uses"] = ["basis:Demo.knownChildObject"]
        child["proof_contract"]["recipe"][0]["bindings"] = [
            {
                "source": "basis:Demo.knownChildObject",
                "role": "the exact known child proposition definition",
                "instantiation": "use Demo.knownChildObject without parameters",
            }
        ]
        child["proof_contract"]["recipe"][0]["output_component_ids"] = [
            "SEM-DEMO-KNOWN-CHILD"
        ]
        child["assembly_basis"] = [
            {
                "declaration": "Demo.knownChildObject",
                "role": "the exact known child proposition definition",
                "check_id": None,
                "declaration_sha256": sha256_bytes(known_block.encode("utf-8")),
                "component_ids": ["SEM-DEMO-KNOWN-CHILD"],
            }
        ]
        child_path = self.root / "lean" / "ProofEngineGates" / "knownChild" / "gate.json"
        child_path.parent.mkdir(parents=True)
        write_entity_manifest(child_path, child)
        write(
            child_path.parent / "Entry.lean",
            "import Demo.Known\nnamespace Demo\ndef KnownChildGate : Prop := knownChildObject\n"
            "theorem closeKnownChildProof : KnownChildGate := by trivial\nend Demo\n",
        )
        write(
            self.root / "lean" / "Demo" / "Main.lean",
            "import Demo.A\nimport Demo.Known\n"
            "namespace Demo\ntheorem main : helper := by trivial\nend Demo\n",
        )
        root["gate_kind"] = "expansion"
        root["dependencies"] = [
            {
                "entity_id": "ENT-KNOWN-CHILD",
                "role": "the exact child already exposed by recursive decomposition",
                "reference_id": "REF-SAMPLE",
            }
        ]
        root["assembly_basis"] = []
        root["proof_contract"]["decomposition_complete"] = False
        root["proof_contract"].pop("recipe")
        root["expansion_contract"] = {
            "completion_rule": (
                "Keep the known child and add further children until the remaining parent "
                "assembly is mechanical."
            ),
            "unresolved_actions": [
                {
                    "id": "EXPAND-REMAINDER",
                    "question": "Identify the one remaining exact paper action after the known child.",
                    "reference_id": "REF-SAMPLE",
                    "expected_children": "one additional exact semantic child gate",
                    "completion_evidence": "a pinned child manifest and a mechanical parent recipe",
                }
            ],
        }
        write_entity_manifest(root_path, root)
        (root_path.parent / "Entry.lean").unlink()
        report = freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        entities = {row["entity_id"]: row for row in report.payload["semantic_entities"]}
        self.assertEqual(entities["ENT-SAMPLE"]["depends_on"], ["ENT-KNOWN-CHILD"])
        self.assertTrue(entities["ENT-SAMPLE"]["expansion_required"])
        self.assertFalse(entities["ENT-SAMPLE"]["execution_ready"])
        build_report, build_entity, _ = entity_build_target(self.paths, "ENT-KNOWN-CHILD")
        self.assertFalse(build_report.errors, build_report.errors)
        module = next(
            row
            for row in build_report.payload["modules"]
            if row["module"] == "ProofEngineGates.knownChild.Entry"
        )
        self.assertFalse(module["root_reachable"])
        self.assertTrue(module["semantic_plan_reachable"])
        self.assertTrue(module["implementation_reachable"])
        self.assertTrue(build_entity["execution_ready"])

    def test_gate_sources_are_discovered_without_repeating_gate_root_include_glob(self) -> None:
        config_path = self.root / ".proof-engine" / "lean.json"
        config = json.loads(config_path.read_text(encoding="utf-8"))
        config["include_globs"] = ["Demo/**/*.lean"]
        config_path.write_bytes(canonical_bytes(config))
        report = scan_lean_graph(self.paths)
        self.assertIn(
            "ProofEngineGates.sample.Entry",
            {row["module"] for row in report.payload["modules"]},
        )

    def test_materialized_gate_entry_module_must_match_its_folder_path(self) -> None:
        manifest_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["lean_contract"]["entry_module"] = "ProofEngineGates.Wrong.Entry"
        write_entity_manifest(manifest_path, manifest)
        with self.assertRaisesRegex(
            Exception,
            "entry_module does not resolve to an existing Lean source",
        ):
            freeze_lean_plan(self.paths, ["ENT-SAMPLE"])

    def test_component_batch_is_atomic_and_plan_drift_is_not_registration_failure(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        write(
            self.root / "lean" / "Demo" / "Batch.lean",
            "namespace Demo\ndef batchObject : Prop := True\nend Demo\n",
        )
        spec_path = self.root / "component-batch.json"
        spec_path.write_bytes(
            canonical_bytes(
                {
                    "schema_version": 1,
                    "components": [
                        {
                            "id": "SEM-DEMO-BATCH",
                            "evidence_kind": "lean-definition",
                            "declaration": "Demo.batchObject",
                            "definition": "The exact local object registered by one batch scan.",
                            "roles": ["object"],
                        },
                        {
                            "id": "SEM-DEMO-BATCH-REFERENCE",
                            "evidence_kind": "reference-definition",
                            "reference_id": "REF-SAMPLE",
                            "definition": "A distinct exact planning-only sample definition from the pinned source.",
                            "roles": ["scope"],
                        },
                    ],
                }
            )
        )
        self.assertEqual(
            main(
                [
                    "--project",
                    str(self.root),
                    "lean",
                    "component",
                    "add-batch",
                    "--file",
                    "component-batch.json",
                ]
            ),
            0,
        )
        registry = json.loads(
            (self.root / ".proof-engine" / "data" / "lean-semantic-components.json")
            .read_text(encoding="utf-8")
        )
        self.assertTrue(
            {"SEM-DEMO-BATCH", "SEM-DEMO-BATCH-REFERENCE"}
            <= {row["id"] for row in registry["components"]}
        )
        spec = json.loads(spec_path.read_text(encoding="utf-8"))
        spec["components"][0]["roles"] = ["target", "carrier", "object", "bound"]
        spec["components"][1]["roles"] = ["transport", "scope", "constraint"]
        spec_path.write_bytes(canonical_bytes(spec))
        batch_command = [
            "--project",
            str(self.root),
            "lean",
            "component",
            "add-batch",
            "--file",
            "component-batch.json",
        ]
        # Registration must use the current content-addressed declaration
        # cache.  A sibling's incomplete manifest must not force a global Lean
        # graph scan merely to merge roles into an already identified object.
        with patch(
            "proof_engine.cli.scan_lean_graph",
            side_effect=AssertionError("component role merge attempted a global scan"),
        ):
            self.assertEqual(main(batch_command), 0)
        merged_bytes = (
            self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
        ).read_bytes()
        merged = json.loads(merged_bytes.decode("utf-8"))
        by_id = {row["id"]: row for row in merged["components"]}
        self.assertEqual(
            by_id["SEM-DEMO-BATCH"]["roles"],
            ["bound", "carrier", "object", "target"],
        )
        self.assertEqual(
            by_id["SEM-DEMO-BATCH-REFERENCE"]["roles"],
            ["constraint", "scope", "transport"],
        )
        with patch(
            "proof_engine.cli.scan_lean_graph",
            side_effect=AssertionError("idempotent component batch attempted a global scan"),
        ):
            self.assertEqual(main(batch_command), 0)
        self.assertEqual(
            (
                self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
            ).read_bytes(),
            merged_bytes,
        )

    def test_component_batch_can_select_a_valid_subset_without_parsing_invalid_siblings(self) -> None:
        write(
            self.root / "lean" / "Demo" / "Selective.lean",
            "namespace Demo\ndef selectedObject : Prop := True\n"
            "theorem rejectedAlias : selectedObject := by trivial\nend Demo\n",
        )
        spec_path = self.root / "selective-component-batch.json"
        spec_path.write_bytes(
            canonical_bytes(
                {
                    "schema_version": 1,
                    "components": [
                        {
                            "id": "SEM-DEMO-SELECTED",
                            "evidence_kind": "lean-definition",
                            "declaration": "Demo.selectedObject",
                            "definition": "The exact selected definition from a mixed component payload.",
                            "roles": ["object"],
                        },
                        {
                            "id": "SEM-DEMO-REJECTED-ALIAS",
                            "evidence_kind": "lean-definition",
                            "declaration": "Demo.rejectedAlias",
                            "definition": "A theorem row that must not poison an independent selected registration.",
                            "roles": ["object"],
                        },
                    ],
                }
            )
        )
        command = [
            "--project",
            str(self.root),
            "lean",
            "component",
            "add-batch",
            "--file",
            "selective-component-batch.json",
            "--component",
            "SEM-DEMO-SELECTED",
        ]
        self.assertEqual(main(command), 0)
        registry = json.loads(
            (self.root / ".proof-engine" / "data" / "lean-semantic-components.json")
            .read_text(encoding="utf-8")
        )
        component_ids = {row["id"] for row in registry["components"]}
        self.assertIn("SEM-DEMO-SELECTED", component_ids)
        self.assertNotIn("SEM-DEMO-REJECTED-ALIAS", component_ids)
        before_rejected = (
            self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
        ).read_bytes()
        self.assertEqual(
            main(command[:-1] + ["SEM-DEMO-REJECTED-ALIAS"]),
            2,
        )
        self.assertEqual(
            (
                self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
            ).read_bytes(),
            before_rejected,
        )

    def test_gate_output_batch_preserves_close_declaration_and_infers_profile_roles(self) -> None:
        manifest_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["mathematical_definition"]["semantic_profile"]["component_ids"][
            "object"
        ] = "SEM-DEMO-CANONICAL-OUTPUT"
        manifest["mathematical_definition"]["semantic_profile"]["component_ids"][
            "normalization"
        ] = "SEM-DEMO-CANONICAL-OUTPUT"
        manifest["proof_contract"]["recipe"][0]["output_component_ids"] = [
            "SEM-DEMO-CANONICAL-OUTPUT"
        ]
        write_entity_manifest(manifest_path, manifest)
        spec_path = self.root / "gate-output-components.json"
        spec_path.write_bytes(
            canonical_bytes(
                {
                    "schema_version": 1,
                    "components": [
                        {
                            "id": "SEM-DEMO-CANONICAL-OUTPUT",
                            "evidence_kind": "gate-output-definition",
                            "producer_entity_id": "ENT-SAMPLE",
                            "planned_declaration": manifest["lean_contract"][
                                "close_declaration"
                            ],
                            "reference_id": "REF-SAMPLE",
                            "definition": (
                                "The exact proposition produced by the canonical sample gate."
                            ),
                            "roles": ["object"],
                        }
                    ],
                }
            )
        )

        self.assertEqual(
            main(
                [
                    "--project",
                    str(self.root),
                    "lean",
                    "component",
                    "add-batch",
                    "--file",
                    "gate-output-components.json",
                ]
            ),
            0,
        )
        registry = json.loads(
            (self.root / ".proof-engine" / "data" / "lean-semantic-components.json")
            .read_text(encoding="utf-8")
        )
        output = next(
            row
            for row in registry["components"]
            if row["id"] == "SEM-DEMO-CANONICAL-OUTPUT"
        )
        self.assertEqual(
            output["planned_declaration"],
            manifest["lean_contract"]["close_declaration"],
        )
        self.assertEqual(output["roles"], ["normalization", "object"])

        # A previously interrupted registry write may leave a mandatory
        # identity field absent.  The exact reviewed payload may complete that
        # missing field, but it still may not replace any nonempty identity.
        output.pop("reference_id")
        registry_path = (
            self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
        )
        registry_path.write_bytes(canonical_bytes(registry))
        self.assertEqual(
            main(
                [
                    "--project",
                    str(self.root),
                    "lean",
                    "component",
                    "add-batch",
                    "--file",
                    "gate-output-components.json",
                ]
            ),
            0,
        )
        repaired = json.loads(registry_path.read_text(encoding="utf-8"))
        repaired_output = next(
            row
            for row in repaired["components"]
            if row["id"] == "SEM-DEMO-CANONICAL-OUTPUT"
        )
        self.assertEqual(repaired_output["reference_id"], "REF-SAMPLE")

    def test_gate_output_batch_upgrades_the_same_reference_semantic_object(self) -> None:
        manifest_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        component_id = "SEM-DEMO-REFERENCE-THEN-OUTPUT"
        manifest["mathematical_definition"]["semantic_profile"]["component_ids"][
            "object"
        ] = component_id
        manifest["proof_contract"]["recipe"][0]["output_component_ids"] = [
            component_id
        ]
        write_entity_manifest(manifest_path, manifest)
        definition = "The exact sample object first planned from paper and now produced in Lean."
        registry_path = self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
        registry = json.loads(registry_path.read_text(encoding="utf-8"))
        registry["components"].append(
            {
                "id": component_id,
                "evidence_kind": "reference-definition",
                "reference_id": "REF-SAMPLE",
                "definition": definition,
                "roles": ["scope"],
            }
        )
        registry["components"].sort(key=lambda row: row["id"])
        registry_path.write_bytes(canonical_bytes(registry))
        spec_path = self.root / "reference-to-output-components.json"
        spec_path.write_bytes(
            canonical_bytes(
                {
                    "schema_version": 1,
                    "components": [
                        {
                            "id": component_id,
                            "evidence_kind": "gate-output-definition",
                            "producer_entity_id": "ENT-SAMPLE",
                            "planned_declaration": manifest["lean_contract"][
                                "close_declaration"
                            ],
                            "reference_id": "REF-SAMPLE",
                            "definition": definition,
                            "roles": ["object"],
                        }
                    ],
                }
            )
        )
        self.assertEqual(
            main(
                [
                    "--project",
                    str(self.root),
                    "lean",
                    "component",
                    "add-batch",
                    "--file",
                    "reference-to-output-components.json",
                ]
            ),
            0,
        )
        upgraded = json.loads(registry_path.read_text(encoding="utf-8"))
        output = next(row for row in upgraded["components"] if row["id"] == component_id)
        self.assertEqual(output["evidence_kind"], "gate-output-definition")
        self.assertEqual(output["producer_entity_id"], "ENT-SAMPLE")
        self.assertEqual(output["roles"], ["object", "scope"])

    def test_gate_output_rebind_to_same_producer_close_is_explicit(self) -> None:
        manifest_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        component_id = "SEM-DEMO-CANONICAL-OUTPUT"
        manifest["mathematical_definition"]["semantic_profile"]["component_ids"][
            "object"
        ] = component_id
        manifest["proof_contract"]["recipe"][0]["output_component_ids"] = [
            component_id
        ]
        write_entity_manifest(manifest_path, manifest)
        registry_path = (
            self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
        )
        registry = json.loads(registry_path.read_text(encoding="utf-8"))
        registry["components"].append(
            {
                "id": component_id,
                "evidence_kind": "gate-output-definition",
                "producer_entity_id": "ENT-SAMPLE",
                "planned_declaration": "Demo.staleHistoricalOutput",
                "reference_id": "REF-SAMPLE",
                "definition": "The exact proposition produced by the canonical sample gate.",
                "roles": ["object"],
            }
        )
        registry["components"].sort(key=lambda row: row["id"])
        registry_path.write_bytes(canonical_bytes(registry))
        spec_path = self.root / "gate-output-components.json"
        spec_path.write_bytes(
            canonical_bytes(
                {
                    "schema_version": 1,
                    "components": [
                        {
                            "id": component_id,
                            "evidence_kind": "gate-output-definition",
                            "producer_entity_id": "ENT-SAMPLE",
                            "planned_declaration": "Demo.stalePayloadOutput",
                            "reference_id": "REF-SAMPLE",
                            "definition": (
                                "The exact proposition produced by the canonical sample gate."
                            ),
                            "roles": ["object"],
                        }
                    ],
                }
            )
        )

        self.assertEqual(
            main(
                [
                    "--project",
                    str(self.root),
                    "lean",
                    "component",
                    "add-batch",
                    "--file",
                    "gate-output-components.json",
                ]
            ),
            2,
        )
        unchanged = json.loads(registry_path.read_text(encoding="utf-8"))
        output = next(row for row in unchanged["components"] if row["id"] == component_id)
        self.assertEqual(output["planned_declaration"], "Demo.staleHistoricalOutput")
        self.assertEqual(
            main(
                [
                    "--project",
                    str(self.root),
                    "lean",
                    "component",
                    "rebind-output",
                    component_id,
                    "--to-producer-close",
                ]
            ),
            0,
        )
        updated = json.loads(registry_path.read_text(encoding="utf-8"))
        output = next(row for row in updated["components"] if row["id"] == component_id)
        self.assertEqual(
            output["planned_declaration"],
            manifest["lean_contract"]["close_declaration"],
        )

    def test_gate_output_rebind_materializes_existing_producer_without_wrapper(self) -> None:
        manifest_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        component_id = "SEM-DEMO-EXISTING-PRODUCER-OUTPUT"
        declaration = "Demo.existingProducer"
        declaration_sha256 = "a" * 64
        manifest["gate_kind"] = "existing-producer"
        manifest["dependencies"] = []
        manifest["assembly_basis"] = []
        manifest["existing_producer"] = {
            "check_id": "CHECK-DEMO-EXISTING-PRODUCER",
            "declaration": declaration,
            "declaration_sha256": declaration_sha256,
        }
        manifest["lean_contract"] = {
            "existing_producer_declaration": declaration,
        }
        manifest["mathematical_definition"]["semantic_profile"]["component_ids"] = {
            "object": component_id,
            "scope": component_id,
            "normalization": component_id,
        }
        manifest["proof_contract"]["recipe"] = []
        manifest["proof_contract"]["max_source_lines"] = 0
        manifest["proof_contract"]["max_local_declarations"] = 0
        write_entity_manifest(manifest_path, manifest)

        registry_path = (
            self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
        )
        registry = json.loads(registry_path.read_text(encoding="utf-8"))
        registry["components"].append(
            {
                "id": component_id,
                "evidence_kind": "gate-output-definition",
                "producer_entity_id": "ENT-SAMPLE",
                "planned_declaration": "Demo.staleWrapper",
                "reference_id": "REF-SAMPLE",
                "definition": "The exact result already proved by the pinned producer.",
                "roles": ["object"],
            }
        )
        registry["components"].sort(key=lambda row: row["id"])
        registry_path.write_bytes(canonical_bytes(registry))

        self.assertEqual(
            main(
                [
                    "--project",
                    str(self.root),
                    "lean",
                    "component",
                    "rebind-output",
                    component_id,
                    "--to-producer-close",
                ]
            ),
            0,
        )
        updated = json.loads(registry_path.read_text(encoding="utf-8"))
        output = next(row for row in updated["components"] if row["id"] == component_id)
        self.assertEqual(output["evidence_kind"], "gate-output-definition")
        self.assertEqual(output["producer_entity_id"], "ENT-SAMPLE")
        self.assertEqual(output["planned_declaration"], declaration)
        self.assertEqual(output["reference_id"], "REF-SAMPLE")
        self.assertEqual(output["roles"], ["normalization", "object", "scope"])
        self.assertNotIn("declaration", output)
        self.assertNotIn("declaration_sha256", output)
        self.assertTrue(
            _self_produced_output_is_declared(
                component_id=component_id,
                planned_declaration=declaration,
                close_declaration=None,
                recipe_outputs=set(),
                semantic_declarations=set(),
                existing_producer_declaration=declaration,
            )
        )

    def test_gate_output_batch_preserves_recipe_local_helper_definition(self) -> None:
        manifest_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        helper_id = "SEM-DEMO-LOCAL-EXPONENT"
        close_id = "SEM-DEMO-CANONICAL-OUTPUT"
        manifest["mathematical_definition"]["semantic_profile"]["component_ids"] = {
            "object": helper_id,
            "scope": helper_id,
            "normalization": close_id,
        }
        original = manifest["proof_contract"]["recipe"][0]
        helper_step = {
            **original,
            "id": "STEP-HELPER",
            "output_component_ids": [helper_id],
            "produces": "Demo.localExponentDefinition",
        }
        close_step = {
            **original,
            "id": "STEP-CLOSE",
            "output_component_ids": [close_id, helper_id],
            "produces": manifest["lean_contract"]["close_declaration"],
        }
        manifest["proof_contract"]["recipe"] = [helper_step, close_step]
        write_entity_manifest(manifest_path, manifest)
        spec_path = self.root / "gate-output-components.json"
        spec_path.write_bytes(
            canonical_bytes(
                {
                    "schema_version": 1,
                    "components": [
                        {
                            "id": helper_id,
                            "evidence_kind": "gate-output-definition",
                            "producer_entity_id": "ENT-SAMPLE",
                            "planned_declaration": "Demo.localExponentDefinition",
                            "reference_id": "REF-SAMPLE",
                            "definition": (
                                "The local exponent definition introduced before the close theorem."
                            ),
                            "roles": ["object"],
                        },
                        {
                            "id": close_id,
                            "evidence_kind": "gate-output-definition",
                            "producer_entity_id": "ENT-SAMPLE",
                            "planned_declaration": manifest["lean_contract"][
                                "close_declaration"
                            ],
                            "reference_id": "REF-SAMPLE",
                            "definition": "The proposition proved by the final close theorem.",
                            "roles": ["normalization"],
                        },
                    ],
                }
            )
        )

        self.assertEqual(
            main(
                [
                    "--project",
                    str(self.root),
                    "lean",
                    "component",
                    "add-batch",
                    "--file",
                    "gate-output-components.json",
                ]
            ),
            0,
        )
        registry = json.loads(
            (
                self.root
                / ".proof-engine"
                / "data"
                / "lean-semantic-components.json"
            ).read_text(encoding="utf-8")
        )
        by_id = {row["id"]: row for row in registry["components"]}
        self.assertEqual(
            by_id[helper_id]["planned_declaration"],
            "Demo.localExponentDefinition",
        )
        self.assertEqual(
            by_id[close_id]["planned_declaration"],
            manifest["lean_contract"]["close_declaration"],
        )

    def test_semantic_definition_output_need_not_occur_in_gate_proposition(self) -> None:
        manifest_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        entry_path = manifest_path.parent / "Entry.lean"
        helper_id = "SEM-DEMO-LOCAL-SEMANTIC-DEFINITION"
        helper_declaration = "Demo.localSemanticDefinition"
        write(
            entry_path,
            "import Demo.A\nnamespace Demo\n"
            "def localSemanticDefinition : Nat := 0\n"
            "def SampleGate : Prop := helper\n"
            "theorem closeSampleProof : SampleGate := by trivial\nend Demo\n",
        )
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["lean_contract"]["semantic_declarations"] = [helper_declaration]
        manifest["mathematical_definition"]["semantic_profile"]["component_ids"][
            "object"
        ] = ["SEM-DEMO-HELPER", helper_id]
        original_step = manifest["proof_contract"]["recipe"][0]
        helper_step = {
            **original_step,
            "id": "STEP-LOCAL-SEMANTIC-DEFINITION",
            "output_component_ids": [helper_id],
            "produces": helper_declaration,
        }
        close_step = {
            **original_step,
            "id": "STEP-CLOSE",
            "output_component_ids": ["SEM-DEMO-HELPER"],
        }
        manifest["proof_contract"]["recipe"] = [helper_step, close_step]
        write_entity_manifest(manifest_path, manifest)
        registry_path = (
            self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
        )
        registry = json.loads(registry_path.read_text(encoding="utf-8"))
        registry["components"].append(
            {
                "id": helper_id,
                "evidence_kind": "gate-output-definition",
                "producer_entity_id": "ENT-SAMPLE",
                "planned_declaration": helper_declaration,
                "reference_id": "REF-SAMPLE",
                "definition": "The transparent local semantic definition exported by the gate unit.",
                "roles": ["object"],
            }
        )
        registry["components"].sort(key=lambda row: row["id"])
        registry_path.write_bytes(canonical_bytes(registry))

        report = scan_lean_graph(self.paths)
        self.assertFalse(
            any(
                "gate interface does not depend on declared semantic components" in error
                and helper_id in error
                for error in report.errors
            ),
            report.errors,
        )

    def test_refresh_basis_uses_official_parser_and_resigns_existing_review(self) -> None:
        manifest_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        previous_hash = manifest["assembly_basis"][0]["declaration_sha256"]
        previous_contract = manifest["adversarial_atomicity_attestation"]["contract_sha256"]
        write(
            self.root / "lean" / "Demo" / "A.lean",
            "namespace Demo\ndef helper : Prop := True ∧ True\nend Demo\n",
        )
        self.assertEqual(
            main(
                [
                    "--project",
                    str(self.root),
                    "lean",
                    "refresh-basis",
                    "--entity",
                    "ENT-SAMPLE",
                    "--resign-existing-review",
                ]
            ),
            0,
        )
        refreshed = json.loads(manifest_path.read_text(encoding="utf-8"))
        self.assertNotEqual(
            previous_hash,
            refreshed["assembly_basis"][0]["declaration_sha256"],
        )
        self.assertNotEqual(
            previous_contract,
            refreshed["adversarial_atomicity_attestation"]["contract_sha256"],
        )
        self.assertEqual(
            refreshed["adversarial_atomicity_attestation"]["reviewer"],
            manifest["adversarial_atomicity_attestation"]["reviewer"],
        )

    def test_refresh_proof_only_basis_preserves_concurrent_unrelated_registry_write(self) -> None:
        manifest_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        source_path = self.root / "lean" / "Demo" / "A.lean"
        original_source = source_path.read_text(encoding="utf-8")
        proof_only_source = original_source.replace(
            "end Demo",
            "theorem proofOnly : True := True.intro\nend Demo",
        )
        manifest["assembly_basis"][0]["declaration"] = "Demo.proofOnly"
        manifest["assembly_basis"][0]["component_ids"] = []
        for step in manifest["proof_contract"]["recipe"]:
            step["uses"] = [
                "basis:Demo.proofOnly" if use == "basis:Demo.helper" else use
                for use in step.get("uses", [])
            ]
            for binding in step.get("bindings", []):
                if binding.get("source") == "basis:Demo.helper":
                    binding["source"] = "basis:Demo.proofOnly"
        write(
            source_path,
            proof_only_source,
        )
        write_entity_manifest(manifest_path, manifest)
        write(
            source_path,
            proof_only_source.replace(
                "theorem proofOnly : True := True.intro",
                "theorem proofOnly : True := by trivial",
            ),
        )
        registry_path = (
            self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
        )
        registry = json.loads(registry_path.read_text(encoding="utf-8"))
        registry["ambient_revision"] = 0
        registry_path.write_bytes(canonical_bytes(registry))
        lock_entries = 0

        @contextmanager
        def mutate_unrelated_registry_before_publish(_path: Path):
            nonlocal lock_entries
            lock_entries += 1
            if lock_entries == 1:
                live = json.loads(registry_path.read_text(encoding="utf-8"))
                live["ambient_revision"] = 1
                registry_path.write_bytes(canonical_bytes(live))
            yield

        with patch(
            "proof_engine.cli.registry_lock",
            mutate_unrelated_registry_before_publish,
        ):
            self.assertEqual(
                main(
                    [
                        "--project",
                        str(self.root),
                        "lean",
                        "refresh-basis",
                        "--entity",
                        "ENT-SAMPLE",
                    ]
                ),
                0,
            )
        refreshed_registry = json.loads(registry_path.read_text(encoding="utf-8"))
        self.assertEqual(refreshed_registry["ambient_revision"], 1)
        self.assertGreaterEqual(lock_entries, 1)

    def test_invalid_unknown_child_after_freeze_reports_instead_of_crashing(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        manifest_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["gate_kind"] = "composite"
        manifest["dependencies"] = [
            {
                "entity_id": "ENT-MISSING",
                "role": "the deliberately missing exact child",
                "reference_id": "REF-SAMPLE",
            }
        ]
        recipe = manifest["proof_contract"]["recipe"][0]
        recipe["uses"] = ["basis:Demo.helper", "entity:ENT-MISSING"]
        recipe["bindings"].append(
            {
                "source": "entity:ENT-MISSING",
                "role": "the deliberately missing exact child",
                "instantiation": "consume the missing child without parameters",
            }
        )
        recipe["bindings"] = sorted(recipe["bindings"], key=lambda row: row["source"])
        write_entity_manifest(manifest_path, manifest)
        report = scan_lean_graph(self.paths)
        self.assertTrue(any("unknown dependencies: ENT-MISSING" in row for row in report.errors))

    def test_atomic_gate_rejects_unresolved_paper_language(self) -> None:
        manifest_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["proof_contract"]["recipe"][0]["transformation"] = (
            "apply the corresponding estimate from the paper and retain the exact object"
        )
        write_entity_manifest(manifest_path, manifest)
        with self.assertRaisesRegex(Exception, "introduce an expansion gate"):
            freeze_lean_plan(self.paths, ["ENT-SAMPLE"])

    def test_frozen_manifest_only_commit_does_not_require_lean_materialization(self) -> None:
        sample_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        sample = json.loads(sample_path.read_text(encoding="utf-8"))
        dependency = {
            **sample,
            "entity_id": "ENT-PLANNED-LEAF",
            "canonical_name": "planned leaf before implementation",
            "mathematical_definition": {
                **sample["mathematical_definition"],
                "statement": "The planned leaf proposition is true on the exact sample object.",
                "semantic_profile": {
                    **sample["mathematical_definition"]["semantic_profile"],
                    "object": "planned leaf sample object",
                },
            },
            "lean_contract": {
                "entry_module": "ProofEngineGates.PlannedLeaf.Entry",
                "gate_declaration": "Demo.PlannedLeafGate",
                "close_declaration": "Demo.closePlannedLeafProof",
            },
        }
        dependency["proof_contract"] = {
            **sample["proof_contract"],
            "recipe": [
                {
                    **sample["proof_contract"]["recipe"][0],
                    "produces": "Demo.closePlannedLeafProof",
                }
            ],
        }
        dependency_path = self.root / "lean" / "ProofEngineGates" / "planned-leaf" / "gate.json"
        dependency_path.parent.mkdir(parents=True)
        write_entity_manifest(dependency_path, dependency)
        write(
            dependency_path.parent / "WORKCARD.md",
            "# Exact target\n\n```lean\ndef PlannedLeafGate : Prop := helper\n```\n",
        )
        sample["dependencies"] = [
            {
                "entity_id": "ENT-PLANNED-LEAF",
                "role": "supplies the planned leaf proposition",
                "reference_id": "REF-SAMPLE",
            }
        ]
        sample["gate_kind"] = "composite"
        sample["proof_contract"]["recipe"][0]["uses"] = [
            "basis:Demo.helper",
            "entity:ENT-PLANNED-LEAF",
        ]
        sample["proof_contract"]["recipe"][0]["bindings"] = [
            *sample["proof_contract"]["recipe"][0]["bindings"],
            {
                "source": "entity:ENT-PLANNED-LEAF",
                "role": "the planned semantic dependency",
                "instantiation": "consume its close theorem without parameters",
            },
        ]
        sample["proof_contract"]["recipe"][0]["bindings"] = sorted(
            sample["proof_contract"]["recipe"][0]["bindings"],
            key=lambda row: row["source"],
        )
        write_entity_manifest(sample_path, sample)
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        subprocess.run(
            ["git", "add", sample_path.relative_to(self.root), dependency_path.relative_to(self.root)],
            cwd=self.root,
            check=True,
        )
        staged_report = scan_lean_graph(self.paths, staged_only=True)
        self.assertFalse(
            any("ENT-PLANNED-LEAF is not fully materialized" in row for row in staged_report.errors),
            staged_report.errors,
        )

    def test_minimal_proof_cone_rejects_unused_theory_copy(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        entry = self.root / "lean" / "ProofEngineGates" / "sample" / "Entry.lean"
        entry.write_text(
            entry.read_text(encoding="utf-8")
            + "namespace Demo\ntheorem unrelatedTheory : True := by trivial\nend Demo\n",
            encoding="utf-8",
        )
        report, _, _ = entity_build_target(self.paths, "ENT-SAMPLE")
        self.assertTrue(any("unused local declarations" in item for item in report.errors))

    def test_minimal_proof_cone_accepts_local_type_used_by_semantic_output(self) -> None:
        direct = {
            "Demo.sampleSemanticRecord": {
                "Demo.SampleSemanticRecord",
                "External.Foundation",
            },
            "Demo.SampleSemanticRecord": set(),
            "External.Foundation": {"External.HiddenImplementation"},
        }

        self.assertEqual(
            _local_semantic_dependency_cone(
                ["Demo.sampleSemanticRecord"],
                direct,
                proof_boundaries={
                    "Demo.sampleSemanticRecord",
                    "External.Foundation",
                },
                local_names={
                    "Demo.sampleSemanticRecord",
                    "Demo.SampleSemanticRecord",
                },
            ),
            {
                "Demo.sampleSemanticRecord",
                "Demo.SampleSemanticRecord",
            },
        )

    def test_proof_dependency_frontier_seals_external_implementation(self) -> None:
        class Parsed:
            def __init__(self, module: str) -> None:
                self.module = module

        direct = {
            "Gate.Entry.close": {"Gate.Entry.helper", "Library.direct"},
            "Gate.Entry.helper": {"Library.second"},
            "Library.direct": {"Library.hidden"},
            "Library.second": {"Library.otherHidden"},
            "Library.hidden": set(),
            "Library.otherHidden": set(),
        }
        declarations = {
            name: Parsed("Gate.Entry" if name.startswith("Gate.Entry") else "Library")
            for name in direct
        }

        self.assertEqual(
            _proof_dependency_frontier(
                "Gate.Entry.close",
                direct,
                declarations_by_name=declarations,
                local_modules={"Gate.Entry"},
                stop_at=set(),
            ),
            {
                "Gate.Entry.close",
                "Gate.Entry.helper",
                "Library.direct",
                "Library.second",
            },
        )

    def test_used_helper_component_counts_its_child_producer_dependency(self) -> None:
        components = {
            "SEM-CHILD-HELPER": {
                "producer_entity_id": "ENT-CHILD",
            },
            "SEM-LOCAL-OUTPUT": {
                "producer_entity_id": "ENT-PARENT",
            },
            "SEM-EXTERNAL": {
                "declaration": "External.definition",
            },
        }

        self.assertEqual(
            _component_producer_dependencies(
                {"SEM-CHILD-HELPER", "SEM-LOCAL-OUTPUT", "SEM-EXTERNAL"},
                components,
                current_entity_id="ENT-PARENT",
            ),
            {"ENT-CHILD"},
        )

    def test_transitive_component_is_normalized_to_declared_direct_child(self) -> None:
        components = {
            "SEM-GRANDCHILD": {"producer_entity_id": "ENT-GRANDCHILD"},
            "SEM-UNRELATED": {"producer_entity_id": "ENT-UNRELATED"},
        }
        entity_index = {
            "ENT-CHILD": {
                "semantic_component_closure_ids": ["SEM-GRANDCHILD"],
            }
        }

        self.assertEqual(
            _interface_component_dependency_entities(
                {"SEM-GRANDCHILD", "SEM-UNRELATED"},
                components,
                direct_dependency_ids=["ENT-CHILD"],
                entity_index=entity_index,
                current_entity_id="ENT-PARENT",
            ),
            {"ENT-CHILD", "ENT-UNRELATED"},
        )

    def test_source_line_limit_counts_physical_lines_without_extra_eof_line(self) -> None:
        entry = self.root / "lean" / "ProofEngineGates" / "sample" / "Entry.lean"
        source = (
            "import Demo.A\nnamespace Demo\n"
            "def SampleGate : Prop := helper\n"
            "theorem closeSampleProof : SampleGate := by trivial\n"
            "end Demo\n"
        )
        write(entry, source)
        manifest_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["proof_contract"]["max_source_lines"] = len(source.splitlines())
        write_entity_manifest(manifest_path, manifest)
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])

        report, entity, _ = entity_build_target(self.paths, "ENT-SAMPLE")

        self.assertFalse(report.errors, report.errors)
        self.assertEqual(entity["source_line_count"], len(source.splitlines()))

    def test_local_binder_does_not_resolve_to_unrelated_global_declaration(self) -> None:
        write(
            self.root / "lean" / "Demo" / "Collision.lean",
            "namespace Demo\ndef localCollision : Prop := True\nend Demo\n",
        )
        entry = self.root / "lean" / "ProofEngineGates" / "sample" / "Entry.lean"
        write(
            entry,
            "import Demo.A\nimport Demo.Collision\nnamespace Demo\n"
            "def SampleGate : Prop := ∀ (X : Prop) (localCollision : Prop), helper\n"
            "theorem closeSampleProof : SampleGate := by\n"
            "  intro X\n"
            "    localCollision\n"
            "  trivial\nend Demo\n",
        )
        manifest_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["mathematical_definition"]["variables"] = "one proposition parameter"
        manifest["proof_contract"]["recipe"][0]["output_type"] = "Demo.SampleGate"
        write_entity_manifest(manifest_path, manifest)
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        report, entity, _ = entity_build_target(self.paths, "ENT-SAMPLE")
        self.assertFalse(report.errors, report.errors)
        self.assertNotIn("Demo.localCollision", entity["unplanned_external_dependencies"])

    def test_tactic_bullet_intro_names_are_local_identifiers(self) -> None:
        declarations = _declarations(
            "Demo.BulletIntro",
            "lean/Demo/BulletIntro.lean",
            (
                "namespace Demo\n"
                "theorem bulletIntro : (True → True) ∧ (True → True) := by\n"
                "  constructor\n"
                "  · intro owner\n"
                "    exact globalTruth\n"
                "  · intro block\n"
                "    exact block\n"
                "end Demo\n"
            ),
            re.compile(r"(?:Gate|Input|Output)$"),
        )

        self.assertEqual(len(declarations), 1)
        self.assertIn("owner", declarations[0].local_identifiers)
        self.assertIn("block", declarations[0].local_identifiers)
        self.assertNotIn("globalTruth", declarations[0].local_identifiers)

    def test_tactic_patterns_and_case_hypotheses_are_local_identifiers(self) -> None:
        declarations = _declarations(
            "Demo.TacticLocals",
            "lean/Demo/TacticLocals.lean",
            (
                "namespace Demo\n"
                "theorem tacticLocals : True := by\n"
                "  obtain ⟨leaf, hbundle⟩ := exists_pair\n"
                "  by_cases hempty : leaf = leaf\n"
                "  · have hleaf := hbundle\n"
                "    have _hleafClass : True := by trivial\n"
                "    trivial\n"
                "  · trivial\n"
                "end Demo\n"
            ),
            re.compile(r"(?:Gate|Input|Output)$"),
        )

        self.assertEqual(len(declarations), 1)
        for name in ("leaf", "hbundle", "hempty", "hleaf", "_hleafClass"):
            self.assertIn(name, declarations[0].local_identifiers)

    def test_existential_binder_names_are_local_identifiers(self) -> None:
        declarations = _declarations(
            "Demo.ExistsBinder",
            "lean/Demo/ExistsBinder.lean",
            (
                "namespace Demo\n"
                "def existsBinder : Prop := ∃ leaf : Nat, leaf = leaf\n"
                "end Demo\n"
            ),
            re.compile(r"(?:Gate|Input|Output)$"),
        )

        self.assertEqual(len(declarations), 1)
        self.assertIn("leaf", declarations[0].local_identifiers)

    def test_noncomputable_definition_binder_is_not_a_global_projection(self) -> None:
        declarations = _declarations(
            "Demo.NoncomputableBinder",
            "lean/Demo/NoncomputableBinder.lean",
            (
                "namespace Demo\n"
                "noncomputable def representative {K : Nat} "
                "(key : Fin K) (owner : Fin K) : Fin K := owner\n"
                "end Demo\n"
            ),
            re.compile(r"(?:Gate|Input|Output)$"),
        )

        self.assertEqual(len(declarations), 1)
        self.assertIn("K", declarations[0].local_identifiers)
        self.assertIn("key", declarations[0].local_identifiers)
        self.assertIn("owner", declarations[0].local_identifiers)

    def test_dotted_declaration_name_is_relative_to_current_namespace(self) -> None:
        declarations = _declarations(
            "Demo.NestedAbbrev",
            "lean/Demo/NestedAbbrev.lean",
            (
                "namespace Demo\n"
                "structure Carrier where\n"
                "  value : Nat\n"
                "abbrev Carrier.Block (carrier : Carrier) := Fin carrier.value\n"
                "end Demo\n"
            ),
            re.compile(r"(?:Gate|Input|Output)$"),
        )

        self.assertEqual(
            [item.name for item in declarations],
            ["Demo.Carrier", "Demo.Carrier.Block", "Demo.Carrier.value"],
        )
        by_name = {item.name: item for item in declarations}
        direct, _ = _resolve_dependencies(declarations, {"Demo.NestedAbbrev": ()})
        self.assertTrue(
            _is_parser_generated_structure_projection(
                "Demo.Carrier.value",
                "Demo.Carrier",
                direct=direct,
                declarations_by_name=by_name,
            )
        )

    def test_workcard_renderer_handles_sealed_legacy_side_condition(self) -> None:
        entity = {
            "entity_id": "ENT-SEALED",
            "canonical_name": "Sealed legacy dependency",
            "mathematical_definition": {
                "statement": "True",
                "variables": "none",
                "semantic_profile": {
                    "object": "truth",
                    "scope": "unit",
                    "normalization": "literal",
                },
            },
            "semantic_reference_id": "REF-TEST",
            "gate_kind": "atomic",
            "semantic_components": [],
            "entry_module": "Demo.Sealed",
            "gate_declaration": "Demo.SealedGate",
            "planned_close_declaration": "Demo.closeSealed",
            "folder": "lean/ProofEngineGates/Sealed",
            "dependencies": [],
            "assembly_basis": [],
            "proof_recipe": [
                {
                    "id": "STEP",
                    "operation": "reuse the sealed condition",
                    "operation_kind": "apply",
                    "uses": ["basis:Demo.helper"],
                    "bindings": [
                        {
                            "source": "basis:Demo.helper",
                            "role": "helper",
                            "instantiation": "the identical sealed inputs",
                        }
                    ],
                    "transformation": "apply the already verified sealed helper",
                    "output": "the literal sealed target",
                    "output_type": "Demo.SealedGate",
                    "output_component_ids": [],
                    "semantic_transports": [],
                    "side_conditions": ["bundle.Nonempty"],
                    "reference_id": "REF-TEST",
                    "produces": "Demo.closeSealed",
                }
            ],
            "adversarial_atomicity_attestation": None,
            "max_local_declarations": 2,
            "max_source_lines": 50,
            "state": "kernel-only",
            "blocked_by": [],
            "expansion_required": False,
            "materialized": True,
        }
        rendered = render_entity_workcards(
            {"semantic_entities": [entity]}, self.root / "generated"
        )
        text = next(iter(rendered.values())).decode("utf-8")

        self.assertIn(
            "bundle.Nonempty <- sealed kernel receipt contract", text
        )

        entity["state"] = "open"
        with self.assertRaisesRegex(
            ValidationError,
            "unstructured proof-recipe side condition escaped validation",
        ):
            render_entity_workcards(
                {"semantic_entities": [entity]}, self.root / "generated"
            )

    def test_local_have_telescope_does_not_resolve_to_unrelated_global_declaration(self) -> None:
        write(
            self.root / "lean" / "Demo" / "Collision.lean",
            "namespace Demo\ndef residue : Prop := helper\nend Demo\n",
        )
        entry = self.root / "lean" / "ProofEngineGates" / "sample" / "Entry.lean"
        write(
            entry,
            "import Demo.A\nimport Demo.Collision\nnamespace Demo\n"
            "def SampleGate : Prop := helper\n"
            "theorem closeSampleProof : SampleGate := by\n"
            "  have transport {Q : Nat} (residue : Prop) : True := by trivial\n"
            "  exact helper\nend Demo\n",
        )
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])

        report, entity, _ = entity_build_target(self.paths, "ENT-SAMPLE")

        self.assertFalse(report.errors, report.errors)
        self.assertNotIn("Demo.residue", entity["unplanned_external_dependencies"])

    def test_big_operator_binder_is_not_a_global_semantic_dependency(self) -> None:
        declarations = _declarations(
            "Demo.Sum",
            "lean/Demo/Sum.lean",
            "namespace Demo\ndef SumGate : Prop := (∑ block : Fin 1, 1) = 1\nend Demo\n",
            re.compile(r"(?:Gate|Input|Output)$"),
        )
        self.assertIn("block", _declaration_local_identifiers(declarations[0]))

        lattice_declarations = _declarations(
            "Demo.Lattice",
            "lean/Demo/Lattice.lean",
            "namespace Demo\ndef LatticeGate : Prop := (⨆ right : Fin 1, True)\nend Demo\n",
            re.compile(r"(?:Gate|Input|Output)$"),
        )
        self.assertIn("right", _declaration_local_identifiers(lattice_declarations[0]))

        sigma_declarations = _declarations(
            "Demo.Sigma",
            "lean/Demo/Sigma.lean",
            "namespace Demo\ndef SigmaGate := (Σ block : Fin 1, Fin block.val)\nend Demo\n",
            re.compile(r"(?:Gate|Input|Output)$"),
        )
        self.assertIn("block", _declaration_local_identifiers(sigma_declarations[0]))

        pi_declarations = _declarations(
            "Demo.Pi",
            "lean/Demo/Pi.lean",
            "namespace Demo\ndef PiGate := (Π leaf : Fin 1, Fin leaf.val)\nend Demo\n",
            re.compile(r"(?:Gate|Input|Output)$"),
        )
        self.assertIn("leaf", _declaration_local_identifiers(pi_declarations[0]))

        subtype_declarations = _declarations(
            "Demo.Subtype",
            "lean/Demo/Subtype.lean",
            "namespace Demo\ndef SubtypeGate (carrier : Finset Nat) := "
            "{b // b 鈭?carrier}\nend Demo\n",
            re.compile(r"(?:Gate|Input|Output)$"),
        )
        self.assertIn("b", _declaration_local_identifiers(subtype_declarations[0]))

    def test_comments_and_strings_do_not_create_declarations_or_dependencies(self) -> None:
        declarations = _declarations(
            "Demo.Commented",
            "lean/Demo/Commented.lean",
            "namespace Demo\n"
            "/-- A prose class of phantom values mentioning block and right. -/\n"
            "def RealGate : Prop := True\n"
            "def message : String := \"theorem FakeGate : Prop := block\"\n"
            "-- def AlsoFakeGate : Prop := right\n"
            "end Demo\n",
            re.compile(r"(?:Gate|Input|Output)$"),
        )
        self.assertEqual([row.name for row in declarations], ["Demo.RealGate", "Demo.message"])

    def test_component_cannot_hide_an_unregistered_semantic_dependency(self) -> None:
        # A component id is not a licence to hide a second mathematical object
        # in the registered definition body.  The second object has neither a
        # component id nor an independent consumer, so the plan must fail.
        helper_path = self.root / "lean" / "Demo" / "A.lean"
        write(
            helper_path,
            "namespace Demo\ndef deepImplementation : Prop := True\n"
            "def helper : Prop := deepImplementation\nend Demo\n",
        )
        components_path = self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
        components = json.loads(components_path.read_text(encoding="utf-8"))
        helper_block = "def helper : Prop := deepImplementation\nend Demo\n"
        components["components"][0]["declaration_sha256"] = sha256_bytes(
            helper_block.encode("utf-8")
        )
        components_path.write_bytes(canonical_bytes(components))
        manifest_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["assembly_basis"][0]["declaration_sha256"] = sha256_bytes(
            helper_block.encode("utf-8")
        )
        write_entity_manifest(manifest_path, manifest)
        with self.assertRaisesRegex(
            Exception,
            "hides unregistered, non-reusable semantic dependencies.*Demo.deepImplementation",
        ):
            freeze_lean_plan(self.paths, ["ENT-SAMPLE"])

    def test_component_dependency_is_machine_closed_by_another_component_id(self) -> None:
        helper_path = self.root / "lean" / "Demo" / "A.lean"
        write(
            helper_path,
            "namespace Demo\ndef deepImplementation : Prop := True\n"
            "def helper : Prop := deepImplementation\nend Demo\n",
        )
        components_path = self.root / ".proof-engine" / "data" / "lean-semantic-components.json"
        components = json.loads(components_path.read_text(encoding="utf-8"))
        helper_block = "def helper : Prop := deepImplementation\nend Demo\n"
        components["components"][0]["declaration_sha256"] = sha256_bytes(
            helper_block.encode("utf-8")
        )
        components["components"].append(
            {
                "id": "SEM-DEMO-DEEP",
                "evidence_kind": "lean-definition",
                "declaration": "Demo.deepImplementation",
                "declaration_sha256": sha256_bytes(
                    "def deepImplementation : Prop := True\n".encode("utf-8")
                ),
                "definition": "The exact nested proposition used by the sample component.",
                "roles": ["object"],
            }
        )
        components_path.write_bytes(canonical_bytes(components))
        manifest_path = self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["assembly_basis"][0]["declaration_sha256"] = sha256_bytes(
            helper_block.encode("utf-8")
        )
        write_entity_manifest(manifest_path, manifest)
        report = freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        self.assertFalse(report.errors, report.errors)
        helper_component = next(
            row
            for row in report.payload["semantic_entities"][0]["semantic_components"]
            if row["id"] == "SEM-DEMO-HELPER"
        )
        self.assertEqual(helper_component["dependency_component_ids"], ["SEM-DEMO-DEEP"])
        entity = report.payload["semantic_entities"][0]
        self.assertEqual(entity["unplanned_external_dependencies"], [])
        self.assertIn(
            "SEM-DEMO-DEEP",
            entity["semantic_component_closure_ids"],
        )

    def test_basis_signature_cannot_hide_a_one_off_semantic_object(self) -> None:
        hidden_block = "structure LocalPayload where\n  value : Nat\n"
        producer_block = (
            "theorem hiddenBasis (_payload : LocalPayload) : helper := by trivial\n"
            "end Demo\n"
        )
        write(
            self.root / "lean" / "Demo" / "HiddenBasis.lean",
            "import Demo.A\nnamespace Demo\n" + hidden_block + producer_block,
        )
        write(
            self.root / "lean" / "Demo" / "Main.lean",
            "import Demo.HiddenBasis\nimport ProofEngineGates.sample.Entry\n"
            "namespace Demo\ntheorem main (_h : SampleGate) : helper := by trivial\nend Demo\n",
        )
        entry_path = self.root / "lean" / "ProofEngineGates" / "sample" / "Entry.lean"
        write(
            entry_path,
            "import Demo.HiddenBasis\nnamespace Demo\ndef SampleGate : Prop := helper\n"
            "theorem closeSampleProof : SampleGate := by exact hiddenBasis ⟨1⟩\nend Demo\n",
        )
        manifest_path = entry_path.parent / "gate.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        manifest["assembly_basis"] = [
            {
                "declaration": "Demo.hiddenBasis",
                "role": "a producer whose signature hides a one-off local payload",
                "check_id": None,
                "declaration_sha256": sha256_bytes(producer_block.encode("utf-8")),
                "component_ids": ["SEM-DEMO-HELPER"],
            }
        ]
        recipe = manifest["proof_contract"]["recipe"][0]
        recipe["uses"] = ["basis:Demo.hiddenBasis"]
        recipe["bindings"] = [
            {
                "source": "basis:Demo.hiddenBasis",
                "role": "the conditional producer on a hidden local payload",
                "instantiation": "instantiate the hidden payload with the natural value one",
            }
        ]
        write_entity_manifest(manifest_path, manifest)
        with self.assertRaisesRegex(
            Exception,
            "assembly basis Demo.hiddenBasis signature hides semantic dependencies.*Demo.LocalPayload",
        ):
            freeze_lean_plan(self.paths, ["ENT-SAMPLE"])

    def test_upstream_entity_is_blocked_until_dependency_is_kernel_only(self) -> None:
        sample_manifest_path = (
            self.root / "lean" / "ProofEngineGates" / "sample" / "gate.json"
        )
        sample = json.loads(sample_manifest_path.read_text(encoding="utf-8"))
        sample["dependencies"] = [
            {
                "entity_id": "ENT-DEPENDENCY",
                "role": "supplies the exact dependency proposition",
                "reference_id": "REF-SAMPLE",
            }
        ]
        sample["gate_kind"] = "composite"
        sample["proof_contract"]["recipe"][0]["uses"] = [
            "basis:Demo.helper",
            "entity:ENT-DEPENDENCY",
        ]
        sample["proof_contract"]["recipe"][0]["bindings"] = [
            *sample["proof_contract"]["recipe"][0]["bindings"],
            {
                "source": "entity:ENT-DEPENDENCY",
                "role": "the exact dependency proposition",
                "instantiation": "consume Demo.closeDependencyProof without parameters",
            },
        ]
        sample["proof_contract"]["recipe"][0]["bindings"] = sorted(
            sample["proof_contract"]["recipe"][0]["bindings"],
            key=lambda row: row["source"],
        )
        write_entity_manifest(sample_manifest_path, sample)
        dependency = {
            **sample,
            "entity_id": "ENT-DEPENDENCY",
            "canonical_name": "sample dependency gate",
            "mathematical_definition": {
                **sample["mathematical_definition"],
                "statement": "The exact dependency proposition is true.",
                "semantic_profile": {
                    **sample["mathematical_definition"]["semantic_profile"],
                    "object": "sample dependency proposition",
                },
            },
            "lean_contract": {
                "entry_module": "ProofEngineGates.dependency.Entry",
                "gate_declaration": "Demo.DependencyGate",
                "close_declaration": "Demo.closeDependencyProof",
            },
            "dependencies": [],
            "gate_kind": "atomic",
        }
        dependency["proof_contract"] = {
            **sample["proof_contract"],
            "recipe": [
                {
                    **sample["proof_contract"]["recipe"][0],
                    "uses": ["basis:Demo.helper"],
                    "bindings": [
                        row
                        for row in sample["proof_contract"]["recipe"][0]["bindings"]
                        if row["source"] == "basis:Demo.helper"
                    ],
                    "produces": "Demo.closeDependencyProof",
                }
            ],
        }
        dependency_path = (
            self.root / "lean" / "ProofEngineGates" / "dependency" / "gate.json"
        )
        dependency_path.parent.mkdir(parents=True)
        write_entity_manifest(dependency_path, dependency)
        write(
            dependency_path.parent / "Entry.lean",
            "import Demo.A\nnamespace Demo\ndef DependencyGate : Prop := helper\n"
            "theorem closeDependencyProof : DependencyGate := by trivial\nend Demo\n",
        )
        write(
            self.root / "lean" / "ProofEngineGates" / "sample" / "Entry.lean",
            "import Demo.A\nimport ProofEngineGates.dependency.Entry\nnamespace Demo\n"
            "def SampleGate : Prop := DependencyGate ∧ helper\n"
            "theorem closeSampleProof : SampleGate := by\n"
            "  exact ⟨closeDependencyProof, by trivial⟩\nend Demo\n",
        )
        report = freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        entities = {row["entity_id"]: row for row in report.payload["semantic_entities"]}
        self.assertTrue(entities["ENT-DEPENDENCY"]["actionable"])
        self.assertEqual(entities["ENT-SAMPLE"]["blocked_by"], ["ENT-DEPENDENCY"])
        build_report, _, _ = entity_build_target(self.paths, "ENT-SAMPLE")
        self.assertTrue(any("blocked; kernel-close first" in row for row in build_report.errors))
        coverage = lean_work_coverage(self.paths)
        coverage_index = {
            row["entity_id"]: row for row in coverage["entities"]
        }
        self.assertEqual(
            coverage_index["ENT-SAMPLE"]["lifecycle_phase"], "decomposed-open"
        )
        status_path = (
            self.root / ".proof-engine" / "data" / "lean-entity-status.json"
        )
        status_path.write_bytes(
            canonical_bytes(
                {
                    "schema_version": 1,
                    "entities": {
                        "ENT-DEPENDENCY": {"state": "kernel-only"},
                        "ENT-SAMPLE": {"state": "open"},
                    },
                }
            )
        )
        advanced = lean_work_coverage(self.paths)
        advanced_index = {
            row["entity_id"]: row for row in advanced["entities"]
        }
        self.assertEqual(
            advanced_index["ENT-DEPENDENCY"]["lifecycle_phase"],
            "needs-correction",
        )
        self.assertEqual(
            advanced_index["ENT-DEPENDENCY"]["kernel_evidence_error"],
            "kernel-only status lacks kernel_evidence",
        )
        self.assertEqual(
            advanced_index["ENT-SAMPLE"]["lifecycle_phase"], "decomposed-open"
        )
        self.assertEqual(
            advanced_index["ENT-SAMPLE"]["blocked_by"], ["ENT-DEPENDENCY"]
        )

    def test_kernel_promotion_ignores_unrelated_pre_adoption_syntax_debt(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        write(
            self.root / "lean" / "Demo" / "Slow.lean",
            "import Demo.A\nnamespace Demo\ntheorem repeatedExpansion : helper := by\n"
            "  unfold helper\n  unfold helper\n  trivial\nend Demo\n",
        )
        main_path = self.root / "lean" / "Demo" / "Main.lean"
        main_path.write_text(
            "import Demo.A\nimport Demo.Slow\nimport ProofEngineGates.sample.Entry\n"
            "namespace Demo\ntheorem main (_h : SampleGate) : helper := by trivial\nend Demo\n",
            encoding="utf-8",
        )
        subprocess.run(["git", "add", "."], cwd=self.root, check=True)
        subprocess.run(["git", "commit", "-qm", "unrelated syntax debt"], cwd=self.root, check=True)
        entry_path = self.root / "lean" / "ProofEngineGates" / "sample" / "Entry.lean"
        self._write_synthetic_formalization_check(
            check_id='CHECK-SAMPLE-GATE',
            entry_path=entry_path,
            stdout_marker='gate-check-pass',
        )
        claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="agent-sample",
            mode="kernelization",
        )
        # A concurrently edited sibling may leave generated global status rows
        # that are outside this claim.  They must remain visible as ambient
        # debt without blocking the selected entity's promotion postcondition.
        config = json.loads(
            (self.root / ".proof-engine" / "lean.json").read_text(encoding="utf-8")
        )
        status_path = self.root / ".proof-engine" / config["entity_status"]
        status_path.write_bytes(
            canonical_bytes(
                {
                    "schema_version": 1,
                    "entities": {
                        "ENT-UNRELATED-CONCURRENT-SIBLING": {"state": "open"}
                    },
                }
            )
        )
        report = promote_lean_entity_kernel_only(
            self.paths, "ENT-SAMPLE", "CHECK-SAMPLE-GATE", "agent-sample"
        )
        entity = next(row for row in report.payload["semantic_entities"] if row["entity_id"] == "ENT-SAMPLE")
        self.assertEqual(entity["state"], "kernel-only")
        self.assertFalse(entity["occupied"])
        self.assertFalse(report.errors, report.errors)

    def test_kernel_promotion_commits_from_focused_evidence_despite_ambient_drift(
        self,
    ) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        entry_path = self.root / "lean" / "ProofEngineGates" / "sample" / "Entry.lean"
        self._write_synthetic_formalization_check(
            check_id='CHECK-SAMPLE-AMBIENT-PROMOTION',
            entry_path=entry_path,
            stdout_marker='ambient-promotion-pass',
        )
        claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="ambient-promotion-owner",
            mode="kernelization",
        )

        def checked_then_ambient_drift(*args: object, **kwargs: object):
            result = run_registered_check(*args, **kwargs)
            write(
                self.root
                / "lean"
                / "ProofEngineGates"
                / "unrelated-inflight"
                / "gate.json",
                "{ unrelated concurrent manifest generation",
            )
            return result

        with patch(
            "proof_engine.lean_graph.run_registered_check",
            side_effect=checked_then_ambient_drift,
        ):
            report = promote_lean_entity_kernel_only(
                self.paths,
                "ENT-SAMPLE",
                "CHECK-SAMPLE-AMBIENT-PROMOTION",
                "ambient-promotion-owner",
            )
        entity = next(
            row
            for row in report.payload["semantic_entities"]
            if row["entity_id"] == "ENT-SAMPLE"
        )
        self.assertEqual(entity["state"], "kernel-only")
        self.assertFalse(entity["occupied"])
        status = json.loads(
            (
                self.root / ".proof-engine" / "data" / "lean-entity-status.json"
            ).read_text(encoding="utf-8")
        )
        self.assertEqual(status["entities"]["ENT-SAMPLE"]["state"], "kernel-only")
        self.assertTrue(
            (
                self.root
                / "lean"
                / "ProofEngineGates"
                / "sample"
                / "kernel-receipt.json"
            ).is_file()
        )

    def test_promote_only_reuses_hash_bound_successful_check_without_execution(
        self,
    ) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        entry_path = self.root / "lean" / "ProofEngineGates" / "sample" / "Entry.lean"
        original_entry = entry_path.read_bytes()
        self._write_synthetic_formalization_check(
            check_id='CHECK-SAMPLE-CACHED-PROMOTION',
            entry_path=entry_path,
            stdout_marker='cached-promotion-pass',
        )
        claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="cached-promotion-owner",
            mode="kernelization",
        )
        with patch(
            "proof_engine.lean_graph.run_registered_check",
            side_effect=AssertionError("missing-cache promotion started a check"),
        ) as missing_cache_runner:
            with self.assertRaisesRegex(
                Exception, "no cached focused admission matches this entity"
            ):
                promote_lean_entity_kernel_only(
                    self.paths,
                    "ENT-SAMPLE",
                    "CHECK-SAMPLE-CACHED-PROMOTION",
                    "cached-promotion-owner",
                    promote_only=True,
                )
        missing_cache_runner.assert_not_called()
        promote_lean_entity_kernel_only(
            self.paths,
            "ENT-SAMPLE",
            "CHECK-SAMPLE-CACHED-PROMOTION",
            "cached-promotion-owner",
        )

        receipt_path = (
            self.root
            / "lean"
            / "ProofEngineGates"
            / "sample"
            / "kernel-receipt.json"
        )
        receipt_path.unlink()
        status_path = self.root / ".proof-engine" / "data" / "lean-entity-status.json"
        status_path.write_bytes(
            canonical_bytes(
                {"schema_version": 1, "entities": {"ENT-SAMPLE": {"state": "open"}}}
            )
        )
        claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="cached-promotion-owner",
            mode="kernelization",
        )
        cache_path = (
            self.root
            / ".proof-engine"
            / "cache"
            / "lean-formalization-checks-v1.json"
        )
        original_cache = cache_path.read_bytes()
        tampered_cache = json.loads(original_cache.decode("utf-8"))
        cache_row = next(iter(tampered_cache["checks"].values()))
        cache_row["receipt"]["command"] = [sys.executable, "-c", "print('fake')"]
        cache_path.write_bytes(canonical_bytes(tampered_cache))
        with self.assertRaisesRegex(
            Exception, "cached Lean formalization receipt hash drifted"
        ):
            promote_lean_entity_kernel_only(
                self.paths,
                "ENT-SAMPLE",
                "CHECK-SAMPLE-CACHED-PROMOTION",
                "cached-promotion-owner",
                promote_only=True,
            )
        cache_path.write_bytes(original_cache)
        entry_path.write_bytes(original_entry + b"\n-- stale cached target\n")
        with self.assertRaisesRegex(
            Exception, "formalization check input drifted after its successful run"
        ):
            promote_lean_entity_kernel_only(
                self.paths,
                "ENT-SAMPLE",
                "CHECK-SAMPLE-CACHED-PROMOTION",
                "cached-promotion-owner",
                promote_only=True,
            )
        entry_path.write_bytes(original_entry)
        with patch(
            "proof_engine.lean_graph.run_registered_check",
            side_effect=AssertionError("promote-only restarted the formalization check"),
        ) as check_runner:
            report = promote_lean_entity_kernel_only(
                self.paths,
                "ENT-SAMPLE",
                "CHECK-SAMPLE-CACHED-PROMOTION",
                "cached-promotion-owner",
                promote_only=True,
            )
        check_runner.assert_not_called()
        entity = next(
            row
            for row in report.payload["semantic_entities"]
            if row["entity_id"] == "ENT-SAMPLE"
        )
        self.assertEqual(entity["state"], "kernel-only")
        self.assertTrue(receipt_path.is_file())

    def test_kernel_promotion_rejects_target_source_drift_after_check(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        entry_path = self.root / "lean" / "ProofEngineGates" / "sample" / "Entry.lean"
        self._write_synthetic_formalization_check(
            check_id='CHECK-SAMPLE-TARGET-DRIFT',
            entry_path=entry_path,
            stdout_marker='target-pass',
        )
        claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="target-drift-owner",
            mode="kernelization",
        )

        def checked_then_target_drift(*args: object, **kwargs: object):
            result = run_registered_check(*args, **kwargs)
            entry_path.write_text(
                entry_path.read_text(encoding="utf-8") + "\n-- target drift\n",
                encoding="utf-8",
            )
            return result

        with patch(
            "proof_engine.lean_graph.run_registered_check",
            side_effect=checked_then_target_drift,
        ):
            with self.assertRaisesRegex(
                Exception,
                "formalization check input drifted after its successful run",
            ):
                promote_lean_entity_kernel_only(
                    self.paths,
                    "ENT-SAMPLE",
                    "CHECK-SAMPLE-TARGET-DRIFT",
                    "target-drift-owner",
                )
        status = json.loads(
            (
                self.root / ".proof-engine" / "data" / "lean-entity-status.json"
            ).read_text(encoding="utf-8")
        )
        self.assertEqual(status["entities"].get("ENT-SAMPLE"), {"state": "open"})
        self.assertFalse(
            (
                self.root
                / "lean"
                / "ProofEngineGates"
                / "sample"
                / "kernel-receipt.json"
            ).exists()
        )

    def test_kernel_promotion_rejects_check_registry_drift_after_check(self) -> None:
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        entry_path = self.root / "lean" / "ProofEngineGates" / "sample" / "Entry.lean"
        check_id = "CHECK-SAMPLE-REGISTRY-DRIFT"
        self._write_synthetic_formalization_check(
            check_id='CHECK-SAMPLE-REGISTRY-DRIFT',
            entry_path=entry_path,
            stdout_marker='registry-pass',
        )
        claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="registry-drift-owner",
            mode="kernelization",
        )

        def checked_then_registry_drift(*args: object, **kwargs: object):
            result = run_registered_check(*args, **kwargs)
            payload = json.loads(self.paths.checks.read_text(encoding="utf-8"))
            payload["checks"][0]["timeout_seconds"] = 31
            self.paths.checks.write_bytes(canonical_bytes(payload))
            return result

        with patch(
            "proof_engine.lean_graph.run_registered_check",
            side_effect=checked_then_registry_drift,
        ):
            with self.assertRaisesRegex(
                Exception,
                "formalization check definition changed while verification was running",
            ):
                promote_lean_entity_kernel_only(
                    self.paths,
                    "ENT-SAMPLE",
                    check_id,
                    "registry-drift-owner",
                )
        status = json.loads(
            (
                self.root / ".proof-engine" / "data" / "lean-entity-status.json"
            ).read_text(encoding="utf-8")
        )
        self.assertEqual(status["entities"].get("ENT-SAMPLE"), {"state": "open"})
        self.assertFalse(
            (
                self.root
                / "lean"
                / "ProofEngineGates"
                / "sample"
                / "kernel-receipt.json"
            ).exists()
        )

    def test_kernel_receipt_requires_fresh_canonical_importable_artifact(self) -> None:
        entry_path = self.root / "lean" / "ProofEngineGates" / "sample" / "Entry.lean"
        check_id = "CHECK-SAMPLE-IMPORTABLE-ARTIFACT"
        artifacts = self._write_synthetic_formalization_check(
            check_id=check_id,
            entry_path=entry_path,
            stdout_marker="artifact-pass",
        )
        source_olean = artifacts["source_olean"]
        source_ilean = artifacts["source_ilean"]
        canonical_olean = artifacts["canonical_olean"]
        freeze_lean_plan(self.paths, ["ENT-SAMPLE"])
        claim_lean_entity(
            self.paths,
            entity_id="ENT-SAMPLE",
            agent_id="artifact-owner",
            mode="kernelization",
        )
        promote_lean_entity_kernel_only(
            self.paths, "ENT-SAMPLE", check_id, "artifact-owner"
        )

        self.assertEqual(canonical_olean.read_bytes(), b"synthetic-olean")
        self.assertFalse(source_olean.exists())
        self.assertFalse(source_ilean.exists())
        receipt_path = (
            self.root
            / "lean"
            / "ProofEngineGates"
            / "sample"
            / "kernel-receipt.json"
        )
        receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
        self.assertEqual(
            receipt["importable_artifact"]["olean_path"],
            "lean/b/lib/lean/ProofEngineGates/sample/Entry.olean",
        )

        canonical_olean.unlink()
        drifted = scan_lean_graph(self.paths)
        self.assertTrue(
            any(
                "importable .olean is missing or stale" in error
                for error in drifted.errors
            ),
            drifted.errors,
        )
        coverage = lean_work_coverage(self.paths)
        row = next(
            item for item in coverage["entities"] if item["entity_id"] == "ENT-SAMPLE"
        )
        self.assertEqual(row["lifecycle_phase"], "needs-correction")
        self.assertIn("importable .olean", row["kernel_evidence_error"])

        # A concurrently edited sibling may be syntactically invalid.  Focused
        # reverification is bound to the selected frozen dependency closure and
        # must not require the entire live project to become parseable first.
        ambient_manifest = (
            self.root
            / "lean"
            / "ProofEngineGates"
            / "ambient-in-progress"
            / "gate.json"
        )
        write(ambient_manifest, '{"schema_version": 3}\n*** Add File: stray patch text')

        repaired = promote_lean_entity_kernel_only(
            self.paths,
            "ENT-SAMPLE",
            check_id,
            "artifact-repair-owner",
            reverify=True,
        )
        repaired_entity = next(
            item
            for item in repaired.payload["semantic_entities"]
            if item["entity_id"] == "ENT-SAMPLE"
        )
        self.assertEqual(repaired_entity["state"], "kernel-only")
        self.assertEqual(canonical_olean.read_bytes(), b"synthetic-olean")

    def test_direct_lean_check_is_rewritten_to_lake_build_module_artifact(self) -> None:
        write(
            self.root / "lean" / "lakefile.toml",
            'name = "ArtifactFixture"\nbuildDir = "b"\n',
        )
        plan = prepare_importable_lean_artifact(
            project_root=self.root,
            lean_root=self.root / "lean",
            entry_module="ProofEngineGates.sample.Entry",
            command=["lake", "env", "lean", "--trust=0", "Entry.lean"],
            cwd=self.root / "lean",
        )
        self.assertIsNotNone(plan)
        assert plan is not None
        output_index = list(plan.command).index("-o")
        self.assertTrue(
            Path(plan.command[output_index + 1])
            .as_posix()
            .endswith("/b/lib/lean/ProofEngineGates/sample/Entry.olean")
        )


class ProjectionConsumerBoundaryTest(unittest.TestCase):
    def test_only_parser_generated_fields_are_excluded_from_independent_reuse(self):
        text = ("namespace Demo\nstructure Payload where\n  value : Nat\n"
                "def readPayload (p : Payload) : Nat := p.value\nend Demo\n")
        declarations = _declarations("Demo", "Demo.lean", text, re.compile(r"Gate$"))
        by_name = {row.name: row for row in declarations}
        direct, _ = _resolve_dependencies(declarations, {"Demo": ()})
        self.assertTrue(_is_parser_generated_structure_projection(
            "Demo.Payload.value", "Demo.Payload", direct=direct, declarations_by_name=by_name))
        self.assertFalse(_is_parser_generated_structure_projection(
            "Demo.readPayload", "Demo.Payload", direct=direct, declarations_by_name=by_name))

    def test_projection_shape_is_bound_to_exact_parent_source_and_dependency(self):
        from dataclasses import replace
        text = "namespace Demo\nstructure Payload where\n  value : Nat\nend Demo\n"
        declarations = _declarations("Demo", "Demo.lean", text, re.compile(r"Gate$"))
        by_name = {row.name: row for row in declarations}
        direct, _ = _resolve_dependencies(declarations, {"Demo": ()})
        projection = by_name["Demo.Payload.value"]
        for changes in ({"path": "Other.lean"}, {"module": "Other"},
                        {"text": "def value : Nat := 1"}, {"identifier_tokens": ()}):
            with self.subTest(changes=changes):
                altered = {**by_name, projection.name: replace(projection, **changes)}
                self.assertFalse(_is_parser_generated_structure_projection(
                    projection.name, "Demo.Payload", direct=direct, declarations_by_name=altered))
        altered_direct = {**direct, projection.name: {"Demo.Payload", "Other"}}
        self.assertFalse(_is_parser_generated_structure_projection(
            projection.name, "Demo.Payload", direct=altered_direct, declarations_by_name=by_name))


if __name__ == "__main__":
    unittest.main()
