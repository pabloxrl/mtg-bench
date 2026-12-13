"""Compare freshly kernel-inspected proof dependencies with the retained record."""
import argparse
import json
from pathlib import Path
from proof_dependencies import inputs, validate

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--record', action='store_true',
                    help='record reviewed dependencies after running the Lean audit')
args = parser.parse_args()
registry = json.loads(Path('proofs/coverage.json').read_text())
actual = {'schema': 1, 'inputs': inputs(),
          'roots': json.loads(Path('.nv-evidence/proof-dependencies.raw.json').read_text())}
validate(actual, registry)
path = Path('proofs/refinement-dependencies.json')
if args.record:
    path.write_text(json.dumps(actual, indent=2, sort_keys=True) + '\n')
else:
    assert json.loads(path.read_text()) == actual, 'contextual proof dependency regression'
print(f'contextual coverage: {len(actual["roots"])} checked proof roots; '
      'no generated implementation or specification bodies traversed')
