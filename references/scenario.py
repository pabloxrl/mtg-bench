"""Convert production traces to versioned, explicit choices and copy identities."""
from collections import defaultdict, deque
from copy import deepcopy

import json
from pathlib import Path

# Stable indexes come from the same reviewed source used by the executable.
SOURCE = Path(__file__).resolve().parents[1] / 'data/registry-source.json'
REVIEW = SOURCE.with_name('registry-reviewed.json')
_source_names = {row['oracle_id']: row['gameplay']['name'] for row in json.loads(SOURCE.read_text())['cards']}
NAMES = [_source_names[row['oracle_id']] for row in sorted(
    json.loads(REVIEW.read_text())['cards'], key=lambda row: row['engine_id'])]


def number(card):
    if card['type'] != 'Card' or not 0 <= card['value'] < len(NAMES):
        raise ValueError(f'Unsupported card: {card}')
    return card['value']


def compile_trace(name, states, actions):
    cards = {}
    zones = []
    permanent_ids = {}
    for player, seat in enumerate(states[0]['seats']):
        # Rust has indistinguishable copies in private piles. Assign once at the
        # opening, then carry identities through observed moves; never rematch boards.
        sequence = seat['hand'] + list(reversed(seat['library']))
        ids = []
        for i, card in enumerate(sequence):
            cid = f'p{player}c{i:02}'
            cards[cid] = NAMES[number(card)]
            ids.append(cid)
        zones.append({'hand': ids[:7], 'library': ids[7:], 'graveyard': [], 'board': []})
    scenario = {'version': 1, 'name': name, 'kind': 'complete-game', 'cards': cards,
                'initial_player': 0, 'life': [s['life'] for s in states[0]['seats']],
                'libraries': [z['hand'] + z['library'] for z in zones],
                'actions': [], 'checkpoints': []}

    def snapshot(state):
        boards = []
        for p, seat in enumerate(state['seats']):
            board = []
            for permanent in seat['board']:
                cid = permanent_ids[permanent['id']]
                board.append({'id': cid, 'card': cards[cid], 'tapped': permanent['tapped'],
                              'summoning_sick': permanent['sick'], 'damage': permanent['damage']})
            boards.append(board)
            for zone in ('hand', 'library', 'graveyard'):
                observed = seat[zone] if zone != 'library' else list(reversed(seat[zone]))
                if [cards[c] for c in zones[p][zone]] != [NAMES[number(c)] for c in observed]:
                    raise ValueError(f'Identity ledger disagrees with Rust {p}/{zone}')
        outcome = state['outcome']
        return {'turn': state['turn'], 'phase': state['phase'],
                'active': ['One', 'Two'].index(state['active']),
                'actor': ['One', 'Two'].index(state['actor']),
                'life': [s['life'] for s in state['seats']],
                'zones': deepcopy(zones), 'boards': boards,
                'combat': [{'attacker': permanent_ids[c['attacker']],
                            'blockers': [permanent_ids[b] for b in c['blockers']],
                            'blocked': c['blocked'], 'assigned': c['assigned'],
                            'assigned_player': c['assigned_player']} for c in state['combat']],
                'first_damage_step': state['first_damage_step'],
                'early_participants': [permanent_ids[i] for i in state['early_participants']],
                'outcome': None if outcome is None else {
                    'winner': ['One', 'Two'].index(outcome['winner']), 'reason': outcome['reason']}}

    scenario['checkpoints'].append(snapshot(states[0]))
    for i, record in enumerate(actions):
        before, after = states[i:i+2]
        player = ['One', 'Two'].index(record['actor'])
        raw = record['action']
        rejected = isinstance(raw, dict) and raw['type'] == 'Rejected'
        if rejected:
            raw = raw['value']
        kind = raw if isinstance(raw, str) else raw['type']
        action = {'kind': kind, 'player': player}
        if rejected:
            if kind not in ('PlayLand', 'Cast', 'Attack', 'Block') or before != after:
                raise ValueError('Invalid rejection probe')
            action['expect'] = 'rejected'
            if kind in ('PlayLand', 'Cast'):
                action.update(card=zones[player]['hand'][raw['value']], payment=[])
            elif kind == 'Attack':
                action['card'] = permanent_ids[raw['value']]
            else:
                action.update({key: permanent_ids[raw[key]] for key in ('attacker', 'blocker')})
            scenario['actions'].append(action)
            scenario['checkpoints'].append(snapshot(after))
            continue
        if kind in ('PlayLand', 'Cast', 'Discard', 'Bottom'):
            cid = zones[player]['hand'].pop(raw['value'])
            action['card'] = cid
            if kind in ('PlayLand', 'Cast'):
                new = [p for p in after['seats'][player]['board'] if p['id'] not in permanent_ids]
                if len(new) != 1:
                    raise ValueError('Expected exactly one newly created permanent')
                permanent_ids[new[0]['id']] = cid
                zones[player]['board'].append(cid)
                prior = {p['id']: p for p in before['seats'][player]['board']}
                action['payment'] = [permanent_ids[p['id']] for p in after['seats'][player]['board']
                                     if p['id'] in prior and not prior[p['id']]['tapped'] and p['tapped']]
            else:
                if kind == 'Discard':
                    zones[player]['graveyard'].append(cid)
                else:
                    offset = before['mulligans'][player] - before['bottom'][player]
                    zones[player]['library'].insert(len(zones[player]['library']) - offset, cid)
        elif kind == 'Attack':
            action['card'] = permanent_ids[raw['value']]
        elif kind in ('Block', 'Assign'):
            action.update({key: permanent_ids[raw[key]] for key in ('attacker', 'blocker')})
        elif kind == 'AssignPlayer':
            action['attacker'] = permanent_ids[raw['attacker']]
        elif kind not in ('Keep', 'Mulligan', 'Pass', 'FinishAttacks', 'FinishBlocks', 'Concede'):
            raise ValueError(f'Unsupported action {kind}')
        if kind in ('Assign', 'AssignPlayer'):
            action['damage_step'] = 'early' if before['first_damage_step'] else 'normal'
        # A mulligan round may redraw either or both players. Record actual complete
        # permutations, not a purported cross-language RNG seed.
        shuffles = {}
        for p in range(2):
            old, new = before['seats'][p], after['seats'][p]
            if after['mulligans'][p] > before['mulligans'][p]:
                pools = defaultdict(deque)
                for cid in zones[p]['hand'] + zones[p]['library']:
                    pools[cards[cid]].append(cid)
                order = [pools[NAMES[number(c)]].popleft()
                         for c in new['hand'] + list(reversed(new['library']))]
                zones[p]['hand'], zones[p]['library'] = order[:7], order[7:]
                shuffles[str(p)] = order
            else:
                new_ids = {x['id'] for x in new['board']}
                for permanent in old['board']:
                    if permanent['id'] not in new_ids:
                        cid = permanent_ids[permanent['id']]
                        zones[p]['board'].remove(cid)
                        zones[p]['graveyard'].append(cid)
                drawn = len(new['hand']) - len(zones[p]['hand'])
                if drawn < 0:
                    raise ValueError('Unaccounted hand removal')
                for _ in range(drawn):
                    zones[p]['hand'].append(zones[p]['library'].pop(0))
        if shuffles:
            action['shuffles'] = shuffles
        scenario['actions'].append(action)
        scenario['checkpoints'].append(snapshot(after))
    return scenario
