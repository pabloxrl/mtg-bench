"""Read the generated declaration inventory, never manufacture extracted code."""
import re
from pathlib import Path

PATTERN = re.compile(
    r'/-- \[([^\]\n]+)\][\s\S]*?-/(?:\s*@\[[\s\S]*?\])*\s*'
    r'(?:noncomputable )?(def|inductive|structure) ([\w.]+)'
)


def inventory():
    groups = {}
    for rust, kind, lean in PATTERN.findall(Path('proofs/generated/MtgEngine.lean').read_text()):
        entry = groups.setdefault(rust, {'rust': rust, 'generated': [], 'status': 'extracted',
                                         'specs': [], 'theorems': [], 'assumptions': []})
        entry['generated'].append('mtg_engine.' + lean)
    return list(groups.values())


def rule_names():
    text = Path('docs/formal-verification-plan.md').read_text().split('## Rules and implementation coverage')[1]
    text = text.split('Card identity is conserved')[0]
    return [line.split('|')[1].strip() for line in text.splitlines()
            if line.startswith('| ')][2:]


def upstream_identifiers():
    """Explicit upstream identifiers, including trait instances and containers.

    Scalar operators and Result/loop are implicit in Lean notation; those remain
    part of the documented pinned model boundary and the transitive axiom audit.
    """
    code = re.sub(r'/\-[\s\S]*?\-/', '', Path('proofs/generated/MtgEngine.lean').read_text())
    names = set(re.findall(r'\b(?:core|alloc|Array|Slice)\.[A-Za-z0-9_.]+', code))
    # Option::clone and its instance are genuinely extracted in this module.
    return sorted('Aeneas.Std.' + n for n in names
                  if not n.startswith('core.option.Option.Insts.CoreCloneClone'))


def require_complete_rules(rules):
    """The release gate has no partial-coverage success state."""
    incomplete = [row['rule'] for row in rules if row['status'] != 'proved-refinement']
    assert not incomplete, 'required rules lack completed refinement: ' + ', '.join(incomplete)
