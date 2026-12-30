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
    token_definitions = {}
    stack = []
    operations = {_source_names[row['oracle_id']]: row['operation']
                  for row in json.loads(REVIEW.read_text())['cards']}
    explicit_priority = "priority" in states[0]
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
    has_activations = any(operations[name].startswith('activate:') for name in cards.values())
    has_shared = any(operations[name].startswith(('trigger:', 'tokens:', 'counters:')) or
                     'prevent_all_damage_to_self' in operations[name] for name in cards.values())
    scenario = {'version': (4 if has_shared else 3 if has_activations else 2) if explicit_priority else 1, 'name': name, 'kind': 'complete-game', 'cards': cards,
                'initial_player': 0, 'life': [s['life'] for s in states[0]['seats']],
                'libraries': [z['hand'] + z['library'] for z in zones],
                'actions': [], 'checkpoints': []}
    if has_shared:
        scenario['tokens'] = token_definitions
    if 'effective' in states[0]:
        scenario['observe_effective'] = True

    def targets(raw):
        if raw is None:
            return []
        values = [raw['value']] if raw['type'] == 'One' else raw['values']
        return [{'player': ['One', 'Two'].index(t['value'])} if t['type'] == 'Player'
                else {'card': permanent_ids[t['value']]} for t in values]

    def snapshot(state):
        boards = []
        if scenario.get('observe_effective') and 'effective' not in state:
            raise ValueError('Missing effective-characteristic observation')
        effective = {p['id']: {k: p[k] for k in ('power', 'toughness', 'flying')}
                     for p in state.get('effective', [])}
        for p, seat in enumerate(state['seats']):
            board = []
            for permanent in seat['board']:
                cid = permanent_ids[permanent['id']]
                board.append({'id': cid, 'card': token_definitions[cid]['definition'] if cid in token_definitions else cards[cid], 'tapped': permanent['tapped'],
                              'summoning_sick': permanent['sick'], 'damage': permanent['damage']})
                if has_shared:
                    board[-1]['counters'] = permanent['plus_one_counters']
                    board[-1]['token'] = permanent['token']
                if (scenario.get('observe_effective') and
                        (cid in token_definitions or cards[cid] not in ('Forest', 'Plains', 'Mountain', 'Island')) and
                        permanent['id'] not in effective):
                    raise ValueError('Missing creature characteristics')
                if permanent['id'] in effective:
                    board[-1]['effective'] = effective.pop(permanent['id'])
            boards.append(board)
            for zone in ('hand', 'library', 'graveyard'):
                observed = seat[zone] if zone != 'library' else list(reversed(seat[zone]))
                if [cards[c] for c in zones[p][zone]] != [NAMES[number(c)] for c in observed]:
                    raise ValueError(f'Identity ledger disagrees with Rust {p}/{zone}')
        if effective:
            raise ValueError('Effective observation refers to a missing object')
        outcome = state['outcome']
        result = {'turn': state['turn'], 'phase': state['phase'],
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
                    'winner': None if outcome['winner'] is None else ['One', 'Two'].index(outcome['winner']), 'reason': outcome['reason']}}
        if has_shared:
            result['pending'] = [dict(card=permanent_ids[entry['source']['object']],
                                      controller=['One', 'Two'].index(entry['source']['controller']),
                                      event=entry['event']) for entry in state['triggers']['pending']]
        if explicit_priority:
            if len(stack) != len(state['stack']):
                raise ValueError('Stack identity ledger length disagrees with Rust')
            for entry, observed in zip(stack, state['stack']):
                if (cards[entry['card']] != NAMES[number(observed['card'])] or
                    entry['controller'] != ['One', 'Two'].index(observed['controller']) or
                    entry['targets'] != targets(observed['targets']) or
                    entry.get('ability', False) != (observed.get('ability') is not None)):
                    raise ValueError('Stack identity ledger disagrees with Rust')
            result.update(stack=deepcopy(stack), mana=[pool['amounts'] for pool in state['mana']],
                          priority_point=state['priority_point'], priority={
                              'active': ['One', 'Two'].index(state['priority']['active']),
                              'holder': ['One', 'Two'].index(state['priority']['holder']),
                              'passed': state['priority']['passed']})
        return result

    scenario['checkpoints'].append(snapshot(states[0]))
    for i, record in enumerate(actions):
        before, after = states[i:i+2]
        deferred_spell = None
        player = ['One', 'Two'].index(record['actor'])
        raw = record['action']
        rejected = isinstance(raw, dict) and raw['type'] == 'Rejected'
        if rejected:
            raw = raw['value']
        kind = raw if isinstance(raw, str) else raw['type']
        action = {'kind': kind, 'player': player}
        if rejected:
            if kind not in ('PlayLand', 'Cast', 'CastPaid', 'CastTargeted', 'Activate', 'ActivateMana', 'Attack', 'Block') or before != after:
                raise ValueError('Invalid rejection probe')
            action['expect'] = 'rejected'
            if kind in ('PlayLand', 'Cast'):
                action.update(card=zones[player]['hand'][raw['value']], payment=[])
            elif kind in ('CastPaid', 'CastTargeted'):
                action.update(card=zones[player]['hand'][raw['hand']], payment=raw['payment']['amounts'])
                if kind == 'CastTargeted':
                    action['targets'] = targets(raw['targets'])
            elif kind == 'Activate':
                action.update(card=permanent_ids[raw['source']], payment=raw['payment']['amounts'],
                              targets=targets(raw['targets']))
            elif kind == 'ActivateMana':
                action['card'] = permanent_ids[raw['value']]
            elif kind == 'Attack':
                action['card'] = permanent_ids[raw['value']]
            else:
                action.update({key: permanent_ids[raw[key]] for key in ('attacker', 'blocker')})
            scenario['actions'].append(action)
            scenario['checkpoints'].append(snapshot(after))
            continue
        if kind in ('CastPaid', 'CastTargeted'):
            cid = zones[player]['hand'].pop(raw['hand'])
            action.update(card=cid, payment=raw['payment']['amounts'])
            chosen = targets(raw['targets']) if kind == 'CastTargeted' else []
            action['targets'] = chosen
            stack.append({'card': cid, 'controller': player, 'targets': chosen})
        elif kind == 'Activate':
            cid = permanent_ids[raw['source']]
            chosen = targets(raw['targets'])
            action.update(card=cid, payment=raw['payment']['amounts'], targets=chosen)
            if not operations[cards[cid]].split('|')[-1].startswith('mana:'):
                stack.append({'card': cid, 'controller': player, 'targets': chosen, 'ability': True})
        elif kind in ('PlaceTrigger', 'RemoveUnplaceableTrigger'):
            index = raw['index'] if kind == 'PlaceTrigger' else raw['value']
            entry = before['triggers']['pending'][index]
            cid = permanent_ids[entry['source']['object']]
            action.update(card=cid, event=entry['event'])
            if kind == 'PlaceTrigger':
                chosen = targets(raw['targets'])
                action['targets'] = chosen
                stack.append(dict(card=cid, controller=player, targets=chosen, ability=True, trigger=True))
        elif kind == 'ActivateMana':
            action['card'] = permanent_ids[raw['value']]
        elif kind in ('PlayLand', 'Cast', 'Discard', 'Bottom'):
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
        if explicit_priority and len(after['stack']) < len(before['stack']):
            if kind != 'Pass' or len(after['stack']) != len(before['stack']) - 1:
                raise ValueError('Expected exactly one resolution after a pass')
            resolved = stack.pop()
            owner = resolved['controller']
            new = [p for p in after['seats'][owner]['board'] if p['id'] not in permanent_ids and p.get('token') is None]
            if resolved.get('ability'):
                if new:
                    raise ValueError('Unsupported physical permanent creation by ability')
            elif new:
                if len(new) != 1 or NAMES[number(new[0]['card'])] != cards[resolved['card']]:
                    raise ValueError('Resolved permanent identity disagrees with stack')
                permanent_ids[new[0]['id']] = resolved['card']
                zones[owner]['board'].append(resolved['card'])
            else:
                # Destruction moves its target during resolution; damage deaths
                # happen in the following state-based action check. Preserve
                # these distinct graveyard orders and the original copy IDs.
                if operations[cards[resolved['card']]].startswith('destroy:'):
                    deferred_spell = (owner, resolved['card'])
                else:
                    zones[owner]['graveyard'].append(resolved['card'])
        # New token identities come from actual Rust allocations, independently
        # of physical copies. Definitions, not origin-card text, name tokens.
        for owner, seat in enumerate(after['seats']):
            for permanent in seat['board']:
                if permanent['id'] not in permanent_ids:
                    definition = permanent.get('token')
                    if not has_shared or definition not in ('Soldier', 'Spirit', 'Goblin'):
                        raise ValueError('Unaccounted battlefield allocation')
                    cid = f't{len(token_definitions):03}'
                    token_definitions[cid] = dict(definition=definition, controller=owner, created_after=i+1)
                    permanent_ids[permanent['id']] = cid
                    zones[owner]['board'].append(cid)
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
                        if permanent.get('token') is None:
                            zones[p]['graveyard'].append(cid)
                if deferred_spell is not None and deferred_spell[0] == p:
                    zones[p]['graveyard'].append(deferred_spell[1])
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
