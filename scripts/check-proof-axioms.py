import json
import re
from pathlib import Path
log = Path('.nv-evidence/proof-axioms.log').read_text()
assert 'error:' not in log and 'sorryAx' not in log, log
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
found = {}
for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log):
    used = {x.strip() for x in axioms.split(',') if x.strip()}
    assert used <= allowed, f'{name}: unexpected axioms {used - allowed}'
    found[name] = used
for name in re.findall(r"'([^']+)' does not depend on any axioms", log):
    found[name] = set()
registry = json.loads(Path('proofs/coverage.json').read_text())
expected = {p['theorem'] for p in registry['proofs']} | {n for s in registry['symbols'] for n in s['generated']}
expected |= {p['theorem'] for p in registry.get('supporting_lemmas', [])}
assert expected <= found.keys(), f'missing axiom audit: {expected - found.keys()}'
print(f'axiom audit: {len(expected)} declarations; only Lean logical axioms permitted')
