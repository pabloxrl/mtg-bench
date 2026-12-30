"""A resumed Lean build reuses only individually checked, unchanged modules."""
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

SPEC = importlib.util.spec_from_file_location(
    "lean_build", Path(__file__).resolve().parents[1] / "scripts/build_lean.py"
)
BUILD = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(BUILD)


class LeanBuildCacheTests(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name).resolve()
        (self.root / "proofs/generated").mkdir(parents=True)
        (self.root / ".tools").mkdir()
        self.generated = self.root / "proofs/generated/MtgEngine.lean"
        self.parent = self.root / "proofs/Parent.lean"
        self.child = self.root / "proofs/Child.lean"
        for source in (self.generated, self.parent, self.child):
            source.write_text("-- source\n")
        self.compiled = []
        self.failure_source = None
        self.mutate = None

    def output(self, command, **kwargs):
        if command[1] == "--version":
            return b"Lean test toolchain\n"
        source = Path(command[-1])
        dependencies = {
            self.generated: [], self.parent: [self.generated], self.child: [self.parent]
        }
        return "\n".join(map(str, dependencies[source])) + "\n"

    def compile(self, command, **kwargs):
        source = Path(command[-1])
        if source == self.failure_source:
            raise subprocess.CalledProcessError(1, command)
        self.compiled.append(source)
        source.with_suffix(".olean").write_text(source.read_text())
        if source == self.mutate:
            source.write_text("-- changed during compilation\n")
        return subprocess.CompletedProcess(command, 0)

    def build(self):
        with patch.dict(os.environ, {"LEAN_PATH": "", "MTG_LEAN_JOBS": "1"}), \
             patch.object(BUILD.subprocess, "check_output", side_effect=self.output), \
             patch.object(BUILD.subprocess, "run", side_effect=self.compile):
            BUILD.build(self.root)

    def records(self):
        return json.loads((self.root / ".tools/lean-build.json").read_text())

    def test_failed_build_keeps_checked_dependencies_and_resume_checks_failure(self):
        self.failure_source = self.child
        with self.assertRaises(subprocess.CalledProcessError):
            self.build()
        self.assertEqual(set(self.records()), {str(self.generated), str(self.parent)})
        self.failure_source = None
        self.compiled.clear()
        self.build()
        self.assertEqual(self.compiled, [self.child])

    def test_changed_source_is_not_cached_as_checked(self):
        self.mutate = self.parent
        with self.assertRaisesRegex(RuntimeError, "Proof source changed"):
            self.build()
        self.assertNotIn(str(self.parent), self.records())
        self.mutate = None
        self.compiled.clear()
        self.build()
        self.assertEqual(self.compiled, [self.parent, self.child])

    def test_source_and_product_changes_invalidate_dependents(self):
        self.build()
        self.compiled.clear()
        self.parent.write_text("-- new source\n")
        self.build()
        self.assertEqual(self.compiled, [self.parent, self.child])
        self.compiled.clear()
        self.parent.with_suffix(".olean").write_text("altered binary")
        self.build()
        self.assertEqual(self.compiled, [self.parent])

    def test_change_after_dependency_check_still_fails_frozen_source_gate(self):
        original_compile = self.compile

        def mutate_dependency(command, **kwargs):
            result = original_compile(command, **kwargs)
            if Path(command[-1]) == self.child:
                self.parent.write_text("-- changed dependency\n")
            return result

        with patch.dict(os.environ, {"LEAN_PATH": "", "MTG_LEAN_JOBS": "1"}), \
             patch.object(BUILD.subprocess, "check_output", side_effect=self.output), \
             patch.object(BUILD.subprocess, "run", side_effect=mutate_dependency):
            with self.assertRaisesRegex(RuntimeError, "Proof sources changed"):
                BUILD.build(self.root)
        self.compiled.clear()
        self.build()
        self.assertEqual(self.compiled, [self.parent, self.child])


if __name__ == "__main__":
    unittest.main()
