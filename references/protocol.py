"""Versioned supported-pool validation, independent of engine execution."""
from collections import Counter
import json
from references.scenario import NAMES, REVIEW, SOURCE

KINDS = {'Keep', 'Mulligan', 'Bottom', 'PlayLand', 'Cast', 'Pass', 'Attack',
         'FinishAttacks', 'Block', 'FinishBlocks', 'Assign', 'AssignPlayer', 'Discard', 'Concede'}


def validate(scenario):
    version = scenario.get('version')
    if version not in (1, 2, 3, 4):
        raise ValueError('Unsupported scenario version')
    if scenario.get('initial_player') != 0 or scenario.get('life') != [20, 20]:
        raise ValueError('Current production Rust constructor requires player 0 and 20 life')
    libraries, cards = scenario['libraries'], scenario['cards']
    if len(libraries) != 2 or any(len(pile) != 40 for pile in libraries):
        raise ValueError('Expected two 40-card teaching decks')
    copies = libraries[0] + libraries[1]
    if len(set(copies)) != 80 or set(copies) != set(cards):
        raise ValueError('Card IDs must be unique and fully partitioned into the libraries')
    reviewed = json.loads(REVIEW.read_text())
    source = json.loads(SOURCE.read_text())['cards']
    names = {row['oracle_id']: row['gameplay']['name'] for row in source}
    lands = {row['gameplay']['name'] for row in source
             if row['gameplay']['type_line'].startswith('Basic Land — ')}
    allowed = [Counter({names[c['oracle_id']]: c['count'] for c in recipe})
               for name, recipe in reviewed['decks'].items() if (version >= 4 or name not in ('triggered_internal', 'effects_internal')) and (version >= 2 or not name.endswith('_internal')) and (version >= 3 or name != 'activated_internal')]
    types = {row['gameplay']['name']: row['gameplay']['type_line'] for row in source}
    operations = {names[row['oracle_id']]: row['operation'] for row in reviewed['cards']}
    kinds = KINDS if version == 1 else (KINDS - {'Cast'}) | {'ActivateMana', 'CastPaid', 'CastTargeted'}
    if version >= 3:
        kinds = kinds | {'Activate'}
    for pile in libraries:
        if Counter(cards[c] for c in pile) not in allowed:
            raise ValueError('Unsupported deck multiset; research catalog presence does not imply support')
    tokens = scenario.get('tokens', {})
    if not isinstance(tokens, dict) or (tokens and version < 4):
        raise ValueError('Tokens require protocol version 4')
    for identity, token in tokens.items():
        if (identity in cards or not isinstance(identity, str) or not isinstance(token, dict) or
                set(token) != {'definition', 'controller', 'created_after'} or
                token['definition'] not in ('Soldier', 'Spirit', 'Goblin') or
                type(token['controller']) is not int or token['controller'] not in (0, 1) or
                type(token['created_after']) is not int or not 1 <= token['created_after'] <= len(scenario['actions'])):
            raise ValueError('Invalid typed token identity')
    if version >= 4:
        kinds |= {'PlaceTrigger', 'RemoveUnplaceableTrigger'}
    owner = {c: p for p, pile in enumerate(libraries) for c in pile}
    owner.update({identity: token['controller'] for identity, token in tokens.items()})
    def known(identity, index):
        return identity in cards or (identity in tokens and tokens[identity]['created_after'] <= index)
    for index, action in enumerate(scenario['actions']):
        if action['kind'] not in kinds or type(action['player']) is not int or action['player'] not in (0, 1):
            raise ValueError('Unsupported action or player')
        for key in ('card', 'attacker', 'blocker'):
            if key in action and not known(action[key], index):
                raise ValueError('Action refers to an unknown copy')
        if 'card' in action and owner[action['card']] != action['player']:
            raise ValueError('Action refers to another player’s copy')
        if action['kind'] in ('Assign', 'AssignPlayer') and action.get('damage_step', 'normal') not in ('early', 'normal'):
            raise ValueError('Unsupported combat damage step')
        payment = action.get('payment', [])
        if version == 1:
            if len(set(payment)) != len(payment) or any(c not in cards or owner[c] != action['player'] or cards[c] not in lands for c in payment):
                raise ValueError('Invalid explicit mana-payment IDs')
        elif action['kind'] in ('CastPaid', 'CastTargeted', 'Activate', 'PlaceTrigger'):
            trigger = action['kind'] == 'PlaceTrigger'
            if action.get('card') not in cards:
                raise ValueError('Spell or ability source must be a physical card')
            if trigger:
                if payment:
                    raise ValueError('Trigger placement has no mana payment')
            elif len(payment) != 6 or any(type(n) is not int or not 0 <= n <= 65535 for n in payment):
                raise ValueError('Expected six bounded mana payment amounts')
            chosen = action.get('targets', [])
            operation = operations[cards[action['card']]]
            activation = action['kind'] == 'Activate'
            if trigger:
                if not operation.startswith('trigger:'):
                    raise ValueError('Source has no reviewed triggered ability')
                _, event, operation = operation.split(':', 2)
                if action.get('event') != {'enter': 'EntersBattlefield', 'dies': 'Dies'}[event]:
                    raise ValueError('Trigger event does not match the reviewed source')
            if activation:
                if not operation.startswith('activate:'):
                    raise ValueError('Source has no reviewed activated ability')
                operation = operation.split('|')[-1]
            creature_only = operation.startswith(('destroy:', 'modify:', 'counters:'))
            arity = (len(operation.removeprefix('damage:').split(','))
                     if operation.startswith('damage:') else 1 if creature_only else 0)
            if (not activation and not trigger and (action['kind'] == 'CastTargeted') != (arity != 0)) or len(chosen) != arity:
                raise ValueError('Target arity does not match the reviewed spell')
            for target in chosen:
                if not isinstance(target, dict) or len(target) != 1:
                    raise ValueError('Malformed target')
                if 'player' in target:
                    if creature_only:
                        raise ValueError('This spell requires a creature target')
                    if type(target['player']) is not int or target['player'] not in (0, 1):
                        raise ValueError('Unknown player target')
                elif ('card' not in target or not known(target['card'], index) or
                      (target['card'] in cards and not types[cards[target['card']]].startswith('Creature — '))):
                    raise ValueError('Unsupported object target')
            if arity == 2 and chosen[0] == chosen[1]:
                raise ValueError('Two distinct targets required')
        elif payment:
            raise ValueError('Payment only belongs to a cast or activation action')
        if action['kind'] == 'RemoveUnplaceableTrigger':
            operation = operations.get(cards.get(action.get('card')), '')
            if not operation.startswith('trigger:') or action.get('targets'):
                raise ValueError('Invalid unplaceable trigger source or targets')
            event = operation.split(':', 2)[1]
            if action.get('event') != {'enter': 'EntersBattlefield', 'dies': 'Dies'}[event]:
                raise ValueError('Trigger event does not match the reviewed source')
        if action['kind'] == 'ActivateMana' and cards.get(action['card']) not in lands:
            raise ValueError('Only reviewed basic-land mana abilities are supported')
        for player, permutation in action.get('shuffles', {}).items():
            if player not in ('0', '1') or len(permutation) != 40 or set(permutation) != set(libraries[int(player)]):
                raise ValueError('Shuffle must specify an exact owned 40-copy permutation')
        if 'expect' in action and (action['expect'] != 'rejected' or action['kind'] not in ('PlayLand', 'Cast', 'CastPaid', 'CastTargeted', 'Activate', 'ActivateMana', 'Attack', 'Block')):
            raise ValueError('Unsupported rejection probe')
