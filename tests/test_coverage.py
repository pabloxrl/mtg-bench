"""Negative checks for the proof coverage gate, without rerunning the extractor."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
from coverage_lib import require_complete_rules


class CoverageGate(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        for directory in ['proofs', 'crates', 'docs', 'scripts', 'data']:
            shutil.copytree(ROOT / directory, self.root / directory,
                            ignore=shutil.ignore_patterns('.lake', '*.olean*', '*.ilean', '*.ir*', '__pycache__'))
        for name in ['Cargo.toml', 'Cargo.lock', 'rust-toolchain.toml']:
            shutil.copy2(ROOT / name, self.root / name)
        self.path = self.root / 'proofs/coverage.json'
        self.registry = json.loads(self.path.read_text())
        baseline = subprocess.run(['python3', 'scripts/check-coverage', '--structural-only'],
                                  cwd=self.root, capture_output=True, text=True)
        self.assertEqual(baseline.returncode, 0, baseline.stdout + baseline.stderr)

    def check_rejected(self):
        self.path.write_text(json.dumps(self.registry))
        result = subprocess.run(['python3', 'scripts/check-coverage', '--structural-only'], cwd=self.root,
                                capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0, result.stdout)

    def test_required_supporting_lemma_cannot_disappear(self):
        required = {line for line in (self.root / 'proofs/required-supporting-lemmas.txt').read_text().splitlines()
                    if line and not line.startswith('#')}
        lemma = next(row for row in self.registry['supporting_lemmas'] if row['theorem'] in required)
        self.registry['supporting_lemmas'].remove(lemma)
        self.check_rejected()

    def test_supporting_lemma_cannot_verify_a_runtime_rule(self):
        self.registry['rules'][0]['theorems'] = [self.registry['supporting_lemmas'][0]['theorem']]
        self.check_rejected()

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
        row = self.registry['rules'][0]
        row['status'] = 'proved-refinement'
        # Even a completed row must fail when reduced to one partial claim.
        row['theorems'] = ['Catalog.table']
        self.check_rejected()

    def test_required_rule_declaration_cannot_disappear(self):
        self.registry['rules'][0]['generated'].pop()
        self.check_rejected()

    def test_contextual_root_cannot_assume_invariant(self):
        root = self.registry['contextual_roots'][0]
        claim = next(p for p in self.registry['proofs'] if p['theorem'] == root)
        claim['assumptions'] = ['Assume the desired invariant per move']
        self.check_rejected()

    def test_generated_call_graph_is_not_proof_evidence(self):
        path = self.root / 'proofs/refinement-dependencies.json'
        report = json.loads(path.read_text())
        witnesses = next(iter(report['roots'].values()))
        declaration, witness = next(iter(witnesses.items()))
        witnesses[declaration] = [witness[0], declaration, declaration]
        path.write_text(json.dumps(report))
        self.check_rejected()

    def test_stale_handwritten_proof_dependencies(self):
        path = self.root / 'proofs/Composition.lean'
        path.write_text(path.read_text() + '\n')
        self.check_rejected()

    def test_missing_contextual_helper_is_rejected(self):
        path = self.root / 'proofs/refinement-dependencies.json'
        report = json.loads(path.read_text())
        declaration = 'mtg_engine.Seat.untap_loop.body'
        self.assertTrue(any(declaration in w for w in report['roots'].values()))
        for witnesses in report['roots'].values():
            witnesses.pop(declaration, None)
        path.write_text(json.dumps(report))
        self.check_rejected()

    def test_forged_proof_edge_fails_fresh_comparison(self):
        path = self.root / 'proofs/refinement-dependencies.json'
        report = json.loads(path.read_text())
        evidence = self.root / '.nv-evidence'
        evidence.mkdir()
        (evidence / 'proof-dependencies.raw.json').write_text(json.dumps(report['roots']))
        command = ['python3', 'scripts/check-proof-dependencies.py']
        baseline = subprocess.run(command, cwd=self.root, capture_output=True, text=True)
        self.assertEqual(baseline.returncode, 0, baseline.stdout + baseline.stderr)
        witnesses = next(iter(report['roots'].values()))
        declaration, witness = next(iter(witnesses.items()))
        witnesses[declaration] = [witness[0], 'Invented.checkedProof', declaration]
        path.write_text(json.dumps(report))
        result = subprocess.run(command, cwd=self.root, capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('contextual proof dependency regression', result.stderr)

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

    def test_opaque_game_function_rejected(self):
        path = self.root / 'proofs/generated/mtg_engine.llbc'
        llbc = json.loads(path.read_text())
        candidates = [f for f in llbc['translated']['fun_decls'] if f and
                      isinstance(f['body'], dict) and 'Structured' in f['body']]
        # Replace all structured bodies: the audit must detect project functions
        # even though all Lean declarations and source hashes remain untouched.
        self.assertTrue(candidates)
        for function in candidates:
            function['body'] = 'Opaque'
        path.write_text(json.dumps(llbc))
        self.check_rejected()

    def test_removed_registered_theorem_rejected(self):
        referenced = {t for row in self.registry['rules'] + self.registry['symbols']
                      for t in row['theorems']}
        theorem = next(p for p in self.registry['proofs'] if p['theorem'] in referenced)
        self.registry['proofs'].remove(theorem)
        self.check_rejected()

    def test_behavior_change_rejected(self):
        command = ['shasum', '-a', '256', '-c', 'proofs/engine-extraction.sha256']
        self.assertEqual(subprocess.run(command, cwd=self.root, capture_output=True).returncode, 0)
        path = self.root / 'crates/engine/src/lib.rs'
        source = path.read_text()
        self.assertIn('life: 20', source)
        path.write_text(source.replace('life: 20', 'life: 19', 1))
        self.assertNotEqual(subprocess.run(command, cwd=self.root, capture_output=True).returncode, 0)

    def test_removed_theorem_and_references_rejected(self):
        theorem = self.registry['proofs'].pop()['theorem']
        for entry in self.registry['rules'] + self.registry['symbols']:
            entry['theorems'] = [t for t in entry['theorems'] if t != theorem]
        self.check_rejected()

    def test_required_rule_downgrade(self):
        # Isolate the completion policy; this does not assert these synthetic
        # statuses have proofs or permit them through the full coverage checker.
        rows = [dict(row, status='proved-refinement') for row in self.registry['rules']]
        require_complete_rules(rows)
        for index in range(len(rows)):
            with self.subTest(rule=rows[index]['rule']):
                downgraded = [dict(row) for row in rows]
                downgraded[index]['status'] = 'extracted'
                with self.assertRaisesRegex(AssertionError, 'required rules lack completed refinement'):
                    require_complete_rules(downgraded)

    def test_default_gate_rejects_required_rule_downgrade(self):
        self.registry['rules'][0]['status'] = 'extracted'
        self.path.write_text(json.dumps(self.registry))
        result = subprocess.run(['python3', 'scripts/check-coverage'], cwd=self.root,
                                capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('required rules lack completed refinement', result.stderr)
