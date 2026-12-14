"""Version-one supported-pool input validation, independent of engine execution."""
from collections import Counter
from references.scenario import NAMES

KINDS = {'Keep', 'Mulligan', 'Bottom', 'PlayLand', 'Cast', 'Pass', 'Attack',
         'FinishAttacks', 'Block', 'FinishBlocks', 'Assign', 'Discard', 'Concede'}


def validate(scenario):
    if scenario.get('version') != 1:
        raise ValueError('Unsupported scenario version')
    if scenario.get('initial_player') != 0 or scenario.get('life') != [20, 20]:
        raise ValueError('Current production Rust constructor requires player 0 and 20 life')
    libraries, cards = scenario['libraries'], scenario['cards']
    if len(libraries) != 2 or any(len(pile) != 40 for pile in libraries):
        raise ValueError('Expected two 40-card teaching decks')
    copies = libraries[0] + libraries[1]
    if len(set(copies)) != 80 or set(copies) != set(cards):
        raise ValueError('Card IDs must be unique and fully partitioned into the libraries')
    allowed = []
    for base in (0, 7):
        allowed.append(Counter({NAMES[base]: 16, **{NAMES[base+n]: 4 for n in range(1, 7)}}))
    fixture = allowed[0].copy()
    del fixture[NAMES[2]]
    fixture[NAMES[14]] = 4
    allowed.append(fixture)
    for pile in libraries:
        if Counter(cards[c] for c in pile) not in allowed:
            raise ValueError('Unsupported deck multiset; research catalog presence does not imply support')
    owner = {c: p for p, pile in enumerate(libraries) for c in pile}
    for action in scenario['actions']:
        if action['kind'] not in KINDS or type(action['player']) is not int or action['player'] not in (0, 1):
            raise ValueError('Unsupported action or player')
        for key in ('card', 'attacker', 'blocker'):
            if key in action and action[key] not in cards:
                raise ValueError('Action refers to an unknown copy')
        if 'card' in action and owner[action['card']] != action['player']:
            raise ValueError('Action refers to another player’s copy')
        payment = action.get('payment', [])
        if len(set(payment)) != len(payment) or any(c not in cards or owner[c] != action['player'] or cards[c] not in ('Forest', 'Plains') for c in payment):
            raise ValueError('Invalid explicit mana-payment IDs')
        for player, permutation in action.get('shuffles', {}).items():
            if player not in ('0', '1') or len(permutation) != 40 or set(permutation) != set(libraries[int(player)]):
                raise ValueError('Shuffle must specify an exact owned 40-copy permutation')
        if 'expect' in action and (action['expect'] != 'rejected' or action['kind'] not in ('PlayLand', 'Cast')):
            raise ValueError('Unsupported rejection probe')
