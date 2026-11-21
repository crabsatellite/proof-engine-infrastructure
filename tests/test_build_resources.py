from __future__ import annotations

import tempfile
import unittest
from pathlib import Path

from proof_engine.build_resources import LEAN_MEMORY_MIB, validate_lean_memory_cap
from proof_engine.errors import ValidationError


class LeanMemoryCapTest(unittest.TestCase):
    def test_accepts_exact_direct_cap(self) -> None:
        self.assertEqual(
            validate_lean_memory_cap(
                ["lake", "env", "lean", "-M16384", "Entry.lean"],
                cwd=Path.cwd(),
            ),
            LEAN_MEMORY_MIB,
        )

    def test_reads_exact_cap_from_wrapper(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            wrapper = root / "build.ps1"
            wrapper.write_text(
                "lake env lean --trust=0 -M 16384 Entry.lean\n",
                encoding="utf-8",
            )
            self.assertEqual(
                validate_lean_memory_cap(
                    ["powershell", "-File", "build.ps1"], cwd=root
                ),
                LEAN_MEMORY_MIB,
            )

    def test_reads_draft_build_cap_from_direct_python_wrapper(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            wrapper = root / "build.py"
            wrapper.write_text(
                "command = ['proof-engine', 'lean', 'draft-build', "
                "'--memory', '16384']\n",
                encoding="utf-8",
            )
            self.assertEqual(
                validate_lean_memory_cap(
                    ["python", "build.py"], cwd=root
                ),
                LEAN_MEMORY_MIB,
            )

    def test_accepts_exact_lower_project_cap_when_explicitly_selected(self) -> None:
        self.assertEqual(
            validate_lean_memory_cap(
                ["lean", "-M", "15000", "Entry.lean"],
                cwd=Path.cwd(),
                declared_mib=15000,
                required_mib=15000,
            ),
            15000,
        )

    def test_rejects_missing_or_nonstandard_cap(self) -> None:
        commands = (
            ["lean", "Entry.lean"],
            ["lean", "-M8192", "Entry.lean"],
            ["lean", "-M32768", "Entry.lean"],
            ["lean", "-M16384", "Entry.lean", "-M32768"],
        )
        for command in commands:
            with self.subTest(command=command), self.assertRaises(ValidationError):
                validate_lean_memory_cap(command, cwd=Path.cwd())

    def test_rejects_nonstandard_declared_cap(self) -> None:
        with self.assertRaises(ValidationError):
            validate_lean_memory_cap(
                ["lean", "-M16384", "Entry.lean"],
                cwd=Path.cwd(),
                declared_mib=32768,
            )

    def test_validation_has_no_shared_lease_state(self) -> None:
        command = ["lean", "-M16384", "Entry.lean"]
        first = validate_lean_memory_cap(command, cwd=Path.cwd())
        second = validate_lean_memory_cap(command, cwd=Path.cwd())
        self.assertEqual((first, second), (LEAN_MEMORY_MIB, LEAN_MEMORY_MIB))
