"""Provenance for contextual refinement through checked proof terms.

This never follows the call graph of generated implementations. A dependency
witness consists only of checked project proof declarations, ending at an
extracted constant referenced by one of those proofs. Full semantic coverage is
still a separately reviewed rule obligation, not inferred from occurrence alone.
"""
import hashlib
import json
from pathlib import Path


def inputs():
    paths = sorted([*Path('proofs').glob('*.lean'),
                    *Path('proofs/generated').glob('*.lean'),
                    Path('proofs/tool-pins.env'), Path('proofs/lake-manifest.json'),
                    Path('scripts/make-proof-dependencies.py'),
                    Path('scripts/proof_dependencies.py')])
    return {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}


def validate(report, registry):
    assert report['schema'] == 1, 'unsupported proof dependency schema'
    assert report['inputs'] == inputs(), 'stale proof dependency provenance'
    roots = registry['contextual_roots']
    assert len(roots) == len(set(roots)), 'duplicate contextual roots'
    assert set(report['roots']) == set(roots), 'contextual root inventory mismatch'
    proofs = {p['theorem']: p for p in registry['proofs']}
    generated = {d for s in registry['symbols'] for d in s['generated']}
    for root, witnesses in report['roots'].items():
        assert root in proofs and not proofs[root]['assumptions'], \
            'contextual root must have no caller-supplied invariant assumptions'
        assert witnesses, 'empty contextual proof coverage'
        for declaration, path in witnesses.items():
            assert declaration in generated, 'unknown contextual declaration'
            assert len(path) >= 2 and path[0] == root and path[-1] == declaration, \
                'malformed contextual proof witness'
            assert not (set(path[:-1]) & generated), \
                'generated implementation traversal is not proof evidence'
    return {root: set(witnesses) for root, witnesses in report['roots'].items()}


def load_checked(registry):
    report = json.loads(Path('proofs/refinement-dependencies.json').read_text())
    return validate(report, registry)
