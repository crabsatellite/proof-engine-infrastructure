from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch


REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "src"))

from proof_engine.installer import install_project
from proof_engine.io import canonical_bytes
from proof_engine.paths import ProjectPaths
import proof_engine.lean_graph as lean_graph


class RetirementCleanupTest(unittest.TestCase):
    canonical_entity_id = "ENT-CANON"
    duplicate_entity_id = "ENT-OLD"

    def setUp(self) -> None:
        self.profile_patch = patch.dict(
            os.environ, {"PROOF_ENGINE_CONFIG": ""}
        )
        self.profile_patch.start()
        self.addCleanup(self.profile_patch.stop)
        self.temporary = tempfile.TemporaryDirectory(
            prefix="proof-engine-retirement-cleanup-"
        )
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name).resolve()
        self.assertTrue(self.root.is_absolute())
        install_project(self.root, project_id="retirement-cleanup-test")
        subprocess.run(
            ["git", "init", "-q"],
            cwd=self.root,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=True,
            creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0),
        )
        lean_root = self.root / "lean"
        source = lean_root / "Demo" / "Main.lean"
        source.parent.mkdir(parents=True, exist_ok=True)
        source.write_text(
            "namespace Demo\n"
            "theorem main : True := by trivial\n"
            "end Demo\n",
            encoding="utf-8",
        )
        self.paths = ProjectPaths.discover(self.root)
        lean_graph.initialize_lean_graph(
            self.paths,
            lean_root="lean",
            git_root=".",
            include_globs=["**/*.lean"],
            root_modules=["Demo.Main"],
            gate_name_regex=r"(?:Gate|Input|Output)$",
            install_hook=False,
        )
        self.config = lean_graph._load_config(self.paths)
        self.registry_path = lean_graph._retired_lean_entities_path(self.config)
        self.real_rmtree = shutil.rmtree

    def _relative(self, path: Path) -> str:
        resolved = path.resolve()
        self.assertTrue(resolved.is_relative_to(self.root))
        return resolved.relative_to(self.root).as_posix()

    def _archive(self) -> dict[str, str]:
        return {
            "remote": "origin",
            "ref": "refs/tags/retirement-cleanup-test",
            "commit": "a" * 40,
        }

    def _read_registry(self) -> dict[str, object]:
        return json.loads(self.registry_path.read_text(encoding="utf-8"))

    def _read_row(self) -> dict[str, object]:
        registry = self._read_registry()
        rows = registry["retired_entities"]
        self.assertIsInstance(rows, dict)
        row = rows[self.duplicate_entity_id]
        self.assertIsInstance(row, dict)
        return row

    def _write_row(self, row: dict[str, object]) -> None:
        self.registry_path.parent.mkdir(parents=True, exist_ok=True)
        self.registry_path.write_bytes(
            canonical_bytes(
                {
                    "schema_version": (
                        lean_graph.LEAN_RETIRED_ENTITY_SCHEMA_VERSION
                    ),
                    "retired_entities": {
                        self.duplicate_entity_id: row,
                    },
                }
            )
        )

    def _pending_row(
        self,
        quarantine: Path,
        *,
        remote_archive: dict[str, str] | None = None,
        retirement_marker: Path | None = None,
    ) -> dict[str, object]:
        row: dict[str, object] = {
            "entity_id": self.duplicate_entity_id,
            "canonical_entity_id": self.canonical_entity_id,
            "original_manifest": (
                "lean/ProofEngineGates/retired-route/gate.json"
            ),
            "quarantine_path": self._relative(quarantine),
            "retirement_marker": (
                self._relative(retirement_marker)
                if retirement_marker is not None
                else None
            ),
            "rewired_consumer_entity_ids": [],
            "semantic_component_replacements": {},
            "lean_contract_replacements": {},
            "local_archived_copy_deleted": False,
        }
        if remote_archive is not None:
            row["remote_archive"] = remote_archive
        return row

    def _make_quarantine(self) -> Path:
        quarantine = (
            self.paths.engine_dir
            / "quarantine"
            / "retired-lean-gates"
            / self.duplicate_entity_id
            / "checkpoint"
        )
        quarantine.mkdir(parents=True)
        (quarantine / "gate.json").write_text("{}", encoding="utf-8")
        return quarantine

    def _checked_rmtree(self, path: str | os.PathLike[str]) -> None:
        target = Path(path).resolve()
        self.assertTrue(target.is_relative_to(self.root))
        self.real_rmtree(target)

    def _failing_rmtree(self, path: str | os.PathLike[str]) -> None:
        target = Path(path).resolve()
        self.assertTrue(target.is_relative_to(self.root))
        raise OSError("simulated retirement cleanup failure")

    def _reconcile(self) -> dict[str, object]:
        return lean_graph.reconcile_retired_lean_entities(
            self.paths,
            reviewer_id="retirement-cleanup-reviewer",
            entity_ids=[self.duplicate_entity_id],
        )

    def _reconcile_patches(self):
        return (
            patch.object(
                lean_graph,
                "_verify_remote_retirement_archive",
                return_value=None,
            ),
            patch.object(
                lean_graph,
                "_advance_dedup_git_milestone",
                return_value={
                    "commit": "b" * 40,
                    "created_commit": False,
                    "scope_paths": [],
                },
            ),
            patch.object(
                lean_graph,
                "_all_parseable_manifest_rows_for_dedup",
                return_value=({}, []),
            ),
        )

    def test_reconcile_delete_failure_keeps_registry_and_marker_pending(
        self,
    ) -> None:
        quarantine = self._make_quarantine()
        marker = (
            self.config.gate_units_root
            / "retired-route"
            / "RETIREMENT.json"
        )
        marker.parent.mkdir(parents=True)
        marker.write_bytes(
            canonical_bytes(
                {
                    "schema_version": 1,
                    "entity_id": self.duplicate_entity_id,
                    "canonical_entity_id": self.canonical_entity_id,
                    "quarantine_path": self._relative(quarantine),
                    "remote_archive": self._archive(),
                    "local_archived_copy_deleted": True,
                    "archive_finalized_at": "2026-01-01T00:00:00Z",
                }
            )
        )
        row = self._pending_row(
            quarantine,
            remote_archive=self._archive(),
            retirement_marker=marker,
        )
        row["local_archived_copy_deleted"] = True
        row["archive_finalized_at"] = "2026-01-01T00:00:00Z"
        self._write_row(row)

        verify, milestone, manifests = self._reconcile_patches()
        with verify, milestone, manifests, patch.object(
            lean_graph.shutil, "rmtree", side_effect=self._failing_rmtree
        ):
            with self.assertRaisesRegex(
                OSError, "simulated retirement cleanup failure"
            ):
                self._reconcile()

        pending = self._read_row()
        self.assertEqual(
            pending["quarantine_path"], self._relative(quarantine)
        )
        self.assertFalse(pending["local_archived_copy_deleted"])
        self.assertEqual(pending["remote_archive"], self._archive())
        self.assertNotIn("archive_finalized_at", pending)
        pending_marker = json.loads(marker.read_text(encoding="utf-8"))
        self.assertEqual(
            pending_marker["quarantine_path"], self._relative(quarantine)
        )
        self.assertFalse(pending_marker["local_archived_copy_deleted"])
        self.assertNotIn("archive_finalized_at", pending_marker)
        self.assertTrue(quarantine.is_dir())

        verify, milestone, manifests = self._reconcile_patches()
        with verify, milestone, manifests, patch.object(
            lean_graph.shutil, "rmtree", side_effect=self._checked_rmtree
        ):
            result = self._reconcile()

        self.assertEqual(
            result["selected_retired_entity_ids"],
            [self.duplicate_entity_id],
        )
        self.assertFalse(quarantine.exists())
        finalized = self._read_row()
        self.assertIsNone(finalized["quarantine_path"])
        self.assertTrue(finalized["local_archived_copy_deleted"])
        self.assertEqual(finalized["remote_archive"], self._archive())
        finalized_marker = json.loads(marker.read_text(encoding="utf-8"))
        self.assertIsNone(finalized_marker["quarantine_path"])
        self.assertTrue(
            finalized_marker["local_archived_copy_deleted"]
        )

    def test_reconcile_new_archive_is_durable_before_delete(self) -> None:
        quarantine = self._make_quarantine()
        self._write_row(self._pending_row(quarantine))

        with patch.object(
            lean_graph,
            "_create_remote_retirement_archive",
            return_value=self._archive(),
        ), patch.object(
            lean_graph,
            "_all_parseable_manifest_rows_for_dedup",
            return_value=({}, []),
        ), patch.object(
            lean_graph.shutil,
            "rmtree",
            side_effect=self._failing_rmtree,
        ):
            with self.assertRaisesRegex(
                OSError, "simulated retirement cleanup failure"
            ):
                self._reconcile()

        pending = self._read_row()
        self.assertEqual(pending["remote_archive"], self._archive())
        self.assertEqual(
            pending["quarantine_path"], self._relative(quarantine)
        )
        self.assertFalse(pending["local_archived_copy_deleted"])
        self.assertTrue(quarantine.is_dir())

    def test_reconcile_does_not_reopen_unrelated_finalized_marker(
        self,
    ) -> None:
        quarantine = self._make_quarantine()
        pending = self._pending_row(quarantine)
        finalized_entity_id = "ENT-FINAL"
        finalized_marker = (
            self.config.gate_units_root
            / "finalized-route"
            / "RETIREMENT.json"
        )
        finalized_marker.parent.mkdir(parents=True)
        finalized_marker_payload = {
            "schema_version": 1,
            "entity_id": finalized_entity_id,
            "canonical_entity_id": self.canonical_entity_id,
            "quarantine_path": None,
            "remote_archive": self._archive(),
            "local_archived_copy_deleted": True,
            "archive_finalized_at": "2026-01-01T00:00:00Z",
        }
        finalized_marker.write_bytes(
            canonical_bytes(finalized_marker_payload)
        )
        finalized = {
            **finalized_marker_payload,
            "original_manifest": (
                "lean/ProofEngineGates/finalized-route/gate.json"
            ),
            "retirement_marker": self._relative(finalized_marker),
            "rewired_consumer_entity_ids": [],
            "semantic_component_replacements": {},
            "lean_contract_replacements": {},
        }
        self.registry_path.write_bytes(
            canonical_bytes(
                {
                    "schema_version": (
                        lean_graph.LEAN_RETIRED_ENTITY_SCHEMA_VERSION
                    ),
                    "retired_entities": {
                        self.duplicate_entity_id: pending,
                        finalized_entity_id: finalized,
                    },
                }
            )
        )

        with patch.object(
            lean_graph,
            "_create_remote_retirement_archive",
            return_value=self._archive(),
        ), patch.object(
            lean_graph,
            "_verify_remote_retirement_archive",
            return_value=None,
        ), patch.object(
            lean_graph,
            "_all_parseable_manifest_rows_for_dedup",
            return_value=({}, []),
        ), patch.object(
            lean_graph.shutil,
            "rmtree",
            side_effect=self._failing_rmtree,
        ):
            with self.assertRaisesRegex(
                OSError, "simulated retirement cleanup failure"
            ):
                lean_graph.reconcile_retired_lean_entities(
                    self.paths,
                    reviewer_id="retirement-cleanup-reviewer",
                    entity_ids=[
                        self.duplicate_entity_id,
                        finalized_entity_id,
                    ],
                )

        self.assertEqual(
            json.loads(finalized_marker.read_text(encoding="utf-8")),
            finalized_marker_payload,
        )

    def test_reconcile_pending_write_failure_does_not_delete(self) -> None:
        quarantine = self._make_quarantine()
        original = self._pending_row(quarantine)
        self._write_row(original)

        with patch.object(
            lean_graph,
            "_create_remote_retirement_archive",
            return_value=self._archive(),
        ), patch.object(
            lean_graph,
            "_all_parseable_manifest_rows_for_dedup",
            return_value=({}, []),
        ), patch.object(
            lean_graph,
            "atomic_write_batch",
            side_effect=OSError("simulated pending write failure"),
        ), patch.object(lean_graph.shutil, "rmtree") as remove:
            with self.assertRaisesRegex(
                OSError, "simulated pending write failure"
            ):
                self._reconcile()

        remove.assert_not_called()
        self.assertEqual(self._read_row(), original)
        self.assertTrue(quarantine.is_dir())

    def test_reconcile_final_write_failure_retries_after_delete(self) -> None:
        quarantine = self._make_quarantine()
        self._write_row(
            self._pending_row(
                quarantine,
                remote_archive=self._archive(),
            )
        )

        verify, milestone, manifests = self._reconcile_patches()
        with verify, milestone, manifests, patch.object(
            lean_graph.shutil, "rmtree", side_effect=self._checked_rmtree
        ), patch.object(
            lean_graph,
            "atomic_write_batch",
            side_effect=OSError("simulated final write failure"),
        ):
            with self.assertRaisesRegex(
                OSError, "simulated final write failure"
            ):
                self._reconcile()

        self.assertFalse(quarantine.exists())
        pending = self._read_row()
        self.assertEqual(
            pending["quarantine_path"], self._relative(quarantine)
        )
        self.assertFalse(pending["local_archived_copy_deleted"])
        self.assertEqual(pending["remote_archive"], self._archive())

        verify, milestone, manifests = self._reconcile_patches()
        with verify, milestone, manifests, patch.object(
            lean_graph.shutil, "rmtree", side_effect=self._checked_rmtree
        ):
            self._reconcile()
        finalized = self._read_row()
        self.assertIsNone(finalized["quarantine_path"])
        self.assertTrue(finalized["local_archived_copy_deleted"])

    def _prepare_manifestless_fixture(
        self,
    ) -> tuple[Path, Path, dict[str, tuple[Path, dict[str, object]]]]:
        canonical_dir = self.config.gate_units_root / "canonical-route"
        duplicate_dir = self.config.gate_units_root / "retired-orphan"
        canonical_dir.mkdir(parents=True)
        duplicate_dir.mkdir(parents=True)
        canonical_manifest = canonical_dir / self.config.gate_manifest_name
        canonical_manifest.write_bytes(
            canonical_bytes({"entity_id": self.canonical_entity_id})
        )
        canonical_workcard = canonical_dir / "WORKCARD.md"
        canonical_workcard.write_text(
            "```lean\n"
            "def ENT_CANONGate : Prop := True\n"
            "```\n",
            encoding="utf-8",
        )
        duplicate_workcard = duplicate_dir / "WORKCARD.md"
        duplicate_workcard.write_text(
            "```lean\n"
            "def ENT_OLDGate : Prop := True\n"
            "```\n",
            encoding="utf-8",
        )
        rows = {
            self.canonical_entity_id: (
                canonical_manifest,
                {"entity_id": self.canonical_entity_id},
            )
        }
        return canonical_manifest, duplicate_dir, rows

    def _retire_manifestless(
        self, duplicate_dir: Path
    ) -> dict[str, object]:
        return lean_graph.retire_manifestless_lean_duplicate(
            self.paths,
            canonical_entity_id=self.canonical_entity_id,
            duplicate_entity_id=self.duplicate_entity_id,
            duplicate_folder=self._relative(duplicate_dir),
            reviewer_id="retirement-cleanup-reviewer",
            reason="the exact fenced Gate bodies are identical",
        )

    def _manifestless_creation_patches(
        self,
        rows: dict[str, tuple[Path, dict[str, object]]],
    ):
        return (
            patch.object(
                lean_graph,
                "_live_manifest_rows_for_dedup",
                return_value=(rows, []),
            ),
            patch.object(
                lean_graph,
                "_all_parseable_manifest_rows_for_dedup",
                return_value=(rows, []),
            ),
            patch.object(
                lean_graph,
                "_create_remote_retirement_archive",
                return_value=self._archive(),
            ),
            patch.object(
                lean_graph,
                "_advance_dedup_git_milestone",
                side_effect=[
                    {
                        "commit": "b" * 40,
                        "created_commit": True,
                        "scope_paths": [],
                    },
                    {
                        "commit": "c" * 40,
                        "created_commit": True,
                        "scope_paths": [],
                    },
                ],
            ),
        )

    def _manifestless_retry_patches(self):
        return (
            patch.object(
                lean_graph,
                "_verify_remote_retirement_archive",
                return_value=None,
            ),
            patch.object(
                lean_graph,
                "_all_parseable_manifest_rows_for_dedup",
                return_value=({}, []),
            ),
            patch.object(
                lean_graph,
                "_advance_dedup_git_milestone",
                return_value={
                    "commit": "d" * 40,
                    "created_commit": True,
                    "scope_paths": [],
                },
            ),
        )

    def test_manifestless_pending_write_failure_restores_source(
        self,
    ) -> None:
        _canonical_manifest, duplicate_dir, rows = (
            self._prepare_manifestless_fixture()
        )
        live, all_rows, archive, milestone = (
            self._manifestless_creation_patches(rows)
        )
        with live, all_rows, archive, milestone, patch.object(
            lean_graph,
            "atomic_write_batch",
            side_effect=OSError("simulated pending write failure"),
        ), patch.object(lean_graph.shutil, "rmtree") as remove:
            with self.assertRaisesRegex(
                OSError, "simulated pending write failure"
            ):
                self._retire_manifestless(duplicate_dir)

        remove.assert_not_called()
        self.assertTrue(duplicate_dir.is_dir())
        self.assertFalse(self.registry_path.exists())

    def test_manifestless_delete_failure_retries_through_public_api(
        self,
    ) -> None:
        _canonical_manifest, duplicate_dir, rows = (
            self._prepare_manifestless_fixture()
        )
        live, all_rows, archive, milestone = (
            self._manifestless_creation_patches(rows)
        )
        with live, all_rows, archive, milestone, patch.object(
            lean_graph.shutil,
            "rmtree",
            side_effect=self._failing_rmtree,
        ):
            with self.assertRaisesRegex(
                OSError, "simulated retirement cleanup failure"
            ):
                self._retire_manifestless(duplicate_dir)

        pending = self._read_row()
        quarantine = self.root / str(pending["quarantine_path"])
        self.assertFalse(duplicate_dir.exists())
        self.assertTrue(quarantine.is_dir())
        self.assertFalse(pending["local_archived_copy_deleted"])
        self.assertEqual(pending["remote_archive"], self._archive())

        verify, all_rows, milestone = self._manifestless_retry_patches()
        with verify, all_rows, milestone, patch.object(
            lean_graph.shutil, "rmtree", side_effect=self._checked_rmtree
        ):
            result = self._retire_manifestless(duplicate_dir)

        self.assertTrue(result["already_retired"])
        self.assertFalse(quarantine.exists())
        finalized = self._read_row()
        self.assertIsNone(finalized["quarantine_path"])
        self.assertTrue(finalized["local_archived_copy_deleted"])

    def test_manifestless_final_write_failure_retries_after_delete(
        self,
    ) -> None:
        _canonical_manifest, duplicate_dir, rows = (
            self._prepare_manifestless_fixture()
        )
        real_atomic_write_batch = lean_graph.atomic_write_batch
        write_calls = 0

        def fail_second_write(
            files: dict[Path, bytes], *, commit_last: Path | None = None
        ) -> None:
            nonlocal write_calls
            write_calls += 1
            if write_calls == 2:
                raise OSError("simulated final write failure")
            real_atomic_write_batch(files, commit_last=commit_last)

        live, all_rows, archive, milestone = (
            self._manifestless_creation_patches(rows)
        )
        with live, all_rows, archive, milestone, patch.object(
            lean_graph.shutil, "rmtree", side_effect=self._checked_rmtree
        ), patch.object(
            lean_graph,
            "atomic_write_batch",
            side_effect=fail_second_write,
        ):
            with self.assertRaisesRegex(
                OSError, "simulated final write failure"
            ):
                self._retire_manifestless(duplicate_dir)

        pending = self._read_row()
        quarantine = self.root / str(pending["quarantine_path"])
        self.assertFalse(duplicate_dir.exists())
        self.assertFalse(quarantine.exists())
        self.assertFalse(pending["local_archived_copy_deleted"])
        self.assertEqual(pending["remote_archive"], self._archive())

        verify, all_rows, milestone = self._manifestless_retry_patches()
        with verify, all_rows, milestone, patch.object(
            lean_graph.shutil, "rmtree", side_effect=self._checked_rmtree
        ):
            result = self._retire_manifestless(duplicate_dir)

        self.assertTrue(result["already_retired"])
        finalized = self._read_row()
        self.assertIsNone(finalized["quarantine_path"])
        self.assertTrue(finalized["local_archived_copy_deleted"])

    def test_manifestless_success_finalizes_after_scoped_delete(
        self,
    ) -> None:
        _canonical_manifest, duplicate_dir, rows = (
            self._prepare_manifestless_fixture()
        )
        live, all_rows, archive, milestone = (
            self._manifestless_creation_patches(rows)
        )
        with live, all_rows, archive, milestone, patch.object(
            lean_graph.shutil, "rmtree", side_effect=self._checked_rmtree
        ):
            result = self._retire_manifestless(duplicate_dir)

        self.assertFalse(result["already_retired"])
        self.assertTrue(result["local_archived_copy_deleted"])
        self.assertEqual(result["remote_archive"], self._archive())
        self.assertIn("retirement_checkpoint_milestone", result)
        self.assertFalse(duplicate_dir.exists())
        finalized = self._read_row()
        self.assertIsNone(finalized["quarantine_path"])
        self.assertTrue(finalized["local_archived_copy_deleted"])
        self.assertEqual(finalized["remote_archive"], self._archive())


if __name__ == "__main__":
    unittest.main()
