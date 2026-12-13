"""Negative checks for the proof coverage gate, without rerunning the extractor."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


class CoverageGate(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        for directory in ['proofs', 'crates', 'docs', 'scripts']:
            shutil.copytree(ROOT / directory, self.root / directory,
                            ignore=shutil.ignore_patterns('.lake', '*.olean*', '*.ilean', '*.ir*', '__pycache__'))
        for name in ['Cargo.toml', 'Cargo.lock', 'rust-toolchain.toml']:
            shutil.copy2(ROOT / name, self.root / name)
        self.path = self.root / 'proofs/coverage.json'
        self.registry = json.loads(self.path.read_text())

    def check_rejected(self):
        self.path.write_text(json.dumps(self.registry))
        result = subprocess.run(['python3', 'scripts/check-coverage'], cwd=self.root,
                                capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0, result.stdout)

    def test_missing_rule(self):
        self.registry['rules'].pop()
        self.check_rejected()

    def test_missing_reachable_symbol(self):
        self.registry['symbols'].pop()
        self.check_rejected()

    def test_unknown_theorem(self):
        self.registry['rules'][0]['theorems'] = ['invented_theorem']
        self.check_rejected()

    def test_partial_proof_cannot_verify_whole_rule(self):
        self.registry['rules'][0]['status'] = 'proved-refinement'
        self.check_rejected()

    def test_generated_axiom_rejected(self):
        path = self.root / 'proofs/generated/MtgEngine.lean'
        path.write_text(path.read_text() + '\naxiom fake : True\n')
        self.check_rejected()

    def test_new_uninventoried_runtime_function_rejected(self):
        path = self.root / 'crates/engine/src/lib.rs'
        path.write_text(path.read_text() + '\nfn overlooked() {}\n')
        self.check_rejected()

    def assert_hash_freshness_rejects(self, relative):
        command = ['shasum', '-a', '256', '-c', 'proofs/engine-extraction.sha256']
        before = subprocess.run(command, cwd=self.root, capture_output=True)
        self.assertEqual(before.returncode, 0, before.stdout + before.stderr)
        path = self.root / relative
        path.write_text(path.read_text() + '\n')
        after = subprocess.run(command, cwd=self.root, capture_output=True)
        self.assertNotEqual(after.returncode, 0)

    def test_stale_source_rejected(self):
        self.assert_hash_freshness_rejects('crates/engine/src/lib.rs')

    def test_stale_generated_output_rejected(self):
        self.assert_hash_freshness_rejects('proofs/generated/MtgEngine.lean')
