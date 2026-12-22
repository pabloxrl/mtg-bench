"""Regression cases for clean dependency snapshots and incremental Lean builds."""
import hashlib
import importlib.util
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]


def load(name):
    spec = importlib.util.spec_from_file_location(name, ROOT / 'scripts' / (name + '.py'))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


integration = load('symphony/integrate')
lean = load('build_lean')


class CacheTests(unittest.TestCase):
    def test_only_intact_downloads_are_seeded(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            source = root / '.tools'
            target = root / 'copy'
            repo = Path('references/m2/example/1')
            directory = source / repo
            directory.mkdir(parents=True)
            names = ('dep.jar', 'local.jar', 'compiler.exe', 'broken.pom', 'link.jar')
            for name in names:
                (directory / name).write_bytes(b'ok')
                (directory / (name + '.sha1')).write_text(hashlib.sha1(b'ok').hexdigest())
            (directory / 'broken.pom').write_bytes(b'bad')
            (directory / 'link.jar').unlink()
            (directory / 'link.jar').symlink_to('dep.jar')
            (directory / '_remote.repositories').write_text(
                ''.join(name + '>central=\n' for name in names) + 'local.jar>=\n')
            (directory / 'dep.jar.lastUpdated').touch()
            (source / 'lean-build.json').touch()
            integration.seed_downloads(source, target)
            self.assertEqual({p.name for p in (target / repo).iterdir()},
                             {'dep.jar', 'dep.jar.sha1', 'compiler.exe', 'compiler.exe.sha1',
                              '_remote.repositories'})
            self.assertFalse((target / 'lean-build.json').exists())
            (directory / 'dep.jar').write_bytes(b'changed')
            self.assertEqual((target / repo / 'dep.jar').read_bytes(), b'ok')

    def test_lean_invalidates_transitive_dependents_and_damaged_products(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            (root / '.tools').mkdir()
            proofs = root / 'proofs'
            (proofs / 'generated').mkdir(parents=True)
            for name in ('generated/MtgEngine', 'A', 'B', 'C'):
                (proofs / (name + '.lean')).touch()
            compiled = []

            def scan(args, **kwargs):
                if args[1] == '--version':
                    return b'lean'
                dependency = {'B': 'A', 'C': 'B'}.get(args[-1].stem)
                return str(proofs / (dependency + '.lean')) if dependency else ''

            def compile_module(args, check):
                compiled.append(args[-1].stem)
                args[-2].write_bytes(b'compiled')

            with patch.dict(os.environ, LEAN_PATH=str(proofs)), patch.object(
                    subprocess, 'check_output', scan), patch.object(subprocess, 'run', compile_module):
                lean.build(root)
                self.assertEqual(len(compiled), 4)
                compiled.clear()
                lean.build(root)
                self.assertEqual(compiled, [])
                (proofs / 'A.lean').write_text('changed')
                lean.build(root)
                self.assertEqual(compiled, ['A', 'B', 'C'])
                compiled.clear()
                (proofs / 'B.olean').write_bytes(b'bad')
                lean.build(root)
                self.assertEqual(compiled, ['B'])
