"""Describe exercised transitions; this measures scenarios, never formal proof."""

import json
from references.scenario import SOURCE, REVIEW

_CARD_KEYWORDS = {r['gameplay']['name']: set(r['gameplay'].get('keywords', []))
                  for r in json.loads(SOURCE.read_text())['cards']}
_LANDS = {r['gameplay']['name'] for r in json.loads(SOURCE.read_text())['cards']
          if r['gameplay']['type_line'].startswith('Basic Land — ')}

_NAMES_BY_ORACLE = {r['oracle_id']: r['gameplay']['name']
                    for r in json.loads(SOURCE.read_text())['cards']}
_OPERATIONS = {_NAMES_BY_ORACLE[r['oracle_id']]: r['operation']
               for r in json.loads(REVIEW.read_text())['cards']}


def coverage(scenario):
    def name(identity):
        if identity in scenario['cards']:
            return scenario['cards'][identity]
        return scenario['tokens'][identity]['definition']

    def keywords(identity):
        if identity in scenario['cards']:
            return _CARD_KEYWORDS[name(identity)]
        return {'Flying'} if name(identity) == 'Spirit' else set()

    seen = set()
    assigned_to = {}
    mulligans = [0, 0]
    states = scenario['checkpoints']
    for index, action in enumerate(scenario['actions']):
        before, after = states[index:index+2]
        if scenario.get('version', 1) >= 4:
            old_objects = {c['id']: c for board in before['boards'] for c in board}
            new_objects = {c['id']: c for board in after['boards'] for c in board}
            if action['kind'] == 'PlaceTrigger':
                seen.add('trigger-' + action['event'])
                if action.get('targets'):
                    seen.add('trigger-target-at-placement')
                if action['card'] not in old_objects:
                    seen.add('trigger-source-disappeared')
                if len(before['pending']) > 1:
                    seen.add('simultaneous-trigger-order')
                if sum(t['controller'] == action['player'] for t in before['pending']) > 1:
                    seen.add('same-controller-trigger-order')
                if len({t['controller'] for t in before['pending']}) > 1:
                    seen.add('apnap-trigger-placement')
            for identity in new_objects.keys() - old_objects.keys():
                if new_objects[identity].get('token'):
                    seen.add('created-' + new_objects[identity]['token'])
            vanished = [identity for identity in old_objects.keys() - new_objects.keys()
                        if old_objects[identity].get('token')]
            if vanished:
                if any(identity in zone['graveyard'] for identity in vanished for zone in after['zones']):
                    raise ValueError('Token retained as physical grave card')
                seen.add('token-ceases-outside-battlefield')
            for identity in old_objects.keys() & new_objects.keys():
                old, new = old_objects[identity], new_objects[identity]
                if new['counters'] > old['counters']:
                    seen.add('plus-one-counter-added')
                    if new.get('token'):
                        seen.add('counter-on-token')
                if old['counters'] and new['counters'] == old['counters'] and before['turn'] < after['turn']:
                    seen.add('counter-survives-cleanup')
                if old['card'] == 'Dawn Elemental' and before['combat'] and after['priority_point'] in ('AfterDamage', 'AfterFirstDamage'):
                    assigned = sum(group['assigned'][j] for group in before['combat']
                                   for j, blocker in enumerate(group['blockers']) if blocker == identity)
                    if assigned > 0 and new['damage'] == old['damage']:
                        seen.add('prevent-assigned-combat-damage')
        if scenario.get('version', 1) >= 2:
            if action['kind'] == 'Activate':
                operation = _OPERATIONS[scenario['cards'][action['card']]]
                source = next(c for c in before['boards'][action['player']] if c['id'] == action['card'])
                if action.get('expect') == 'rejected':
                    if before != after:
                        raise ValueError('Rejected activation changed a checkpoint')
                    if operation.startswith('activate:tap|') and source['summoning_sick']:
                        seen.add('activation-sickness-rejection')
                    elif operation.startswith('activate:tap|') and source['tapped']:
                        seen.add('activation-tapped-rejection')
                    elif operation.startswith('activate:none|') and not any(action['payment']):
                        seen.add('activation-payment-rejection')
                else:
                    seen.add('activated-' + scenario['cards'][action['card']])
                    if operation.split('|')[-1].startswith('mana:'):
                        if before['stack'] == after['stack'] and before['actor'] == after['actor']:
                            seen.add('creature-mana-immediate')
                    else:
                        seen.add('ability-announcement')
                        if before['stack']:
                            seen.add('ability-response')
                        new = next(c for c in after['boards'][action['player']] if c['id'] == action['card'])
                        if new['tapped'] and not source['tapped']:
                            seen.add('ability-tap-cost-before-effect')
                        if sum(before['mana'][action['player']]) > sum(after['mana'][action['player']]):
                            seen.add('ability-mana-cost-before-effect')
            if action['kind'] == 'ActivateMana':
                seen.add('explicit-mana-activation')
            if action['kind'] in ('CastPaid', 'CastTargeted') and action.get('expect') != 'rejected':
                seen.add('spell-announcement')
                if before['stack']:
                    seen.add('stack-response')
                if action.get('targets'):
                    seen.add('targets-at-announcement')
            if len(after['stack']) < len(before['stack']):
                seen.add('lifo-resolution')
                resolved = before['stack'][-1]
                operation = _OPERATIONS[scenario['cards'][resolved['card']]]
                if resolved.get('ability'):
                    if not any(resolved['card'] in z['board'] for z in before['zones']):
                        seen.add('ability-source-independent')
                    operation = operation.split(':', 2)[2] if resolved.get('trigger') else operation.split('|')[-1]
                targets = resolved['targets']
                live = {c['id'] for board in before['boards'] for c in board}
                prior = {c['id']: c for board in before['boards'] for c in board}
                current = {c['id']: c for board in after['boards'] for c in board}
                def legal_target(target):
                    if 'player' in target:
                        return True
                    card = prior.get(target['card'])
                    if card is None:
                        return False
                    if operation == 'destroy:flying':
                        return card.get('effective', {}).get('flying', False)
                    if operation == 'destroy:tapped':
                        return card['tapped']
                    return True
                legal = sum(legal_target(target) for target in targets)
                if operation.startswith('draw:'):
                    player = resolved['controller']
                    drawn = len(before['zones'][player]['library']) - len(after['zones'][player]['library'])
                    if drawn == int(operation.split(':')[1]):
                        seen.add('draw-' + str(drawn))
                    if after['outcome'] and after['outcome']['reason'] == 'EmptyLibrary':
                        seen.add('spell-draw-deck-out')
                if operation.startswith('destroy:') and legal:
                    if any(t.get('card') in prior and t['card'] not in current for t in targets):
                        seen.add(operation.replace(':', '-'))
                if operation.startswith('modify:') and legal:
                    for target in targets:
                        key = target.get('card')
                        if key not in prior or key not in current:
                            continue
                        old, new = prior[key].get('effective'), current[key].get('effective')
                        if old is None or new is None:
                            continue
                        if old['power'] != new['power'] or old['toughness'] != new['toughness']:
                            seen.add('temporary-power-toughness-' + operation.split(':')[1].split(',')[0])
                        if not old['flying'] and new['flying']:
                            seen.add('temporary-flying')
                if targets and legal == 0:
                    seen.add('all-targets-illegal')
                elif 0 < legal < len(targets):
                    seen.add('partially-legal-targets')
            if action['kind'] == 'Pass' and before['priority']['passed'] and not before['stack']:
                if any(sum(pool) for pool in before['mana']) and not any(sum(pool) for pool in after['mana']):
                    seen.add('mana-pool-expiration')
        if action['kind'] == 'Attack' and action.get('expect') != 'rejected':
            intrinsic = keywords(action['card'])
            old = next(c for c in before['boards'][action['player']] if c['id'] == action['card'])
            new = next(c for c in after['boards'][action['player']] if c['id'] == action['card'])
            if 'Flying' in intrinsic:
                seen.add('flying-attack')
            if 'Vigilance' in intrinsic and not new['tapped']:
                seen.add('vigilance-untapped-attack')
            if 'Haste' in intrinsic and old['summoning_sick']:
                seen.add('haste-sick-attack')
        if action['kind'] == 'Block' and action.get('expect') != 'rejected':
            attacker = keywords(action['attacker'])
            blocker = keywords(action['blocker'])
            if 'Flying' in attacker and 'Reach' in blocker:
                seen.add('reach-blocks-flying')
            if 'Flying' in attacker and 'Flying' in blocker:
                seen.add('flying-blocks-flying')
            if 'Reach' in attacker and not blocker.intersection({'Flying', 'Reach'}):
                seen.add('reach-is-not-evasion')
        if action['kind'] == 'Assign':
            targets = assigned_to.setdefault((before['turn'], action['attacker']), set())
            targets.add(action['blocker'])
            if len(targets) > 1:
                seen.add('distributed-combat-damage')
        if action['kind'] in ('Assign', 'AssignPlayer'):
            source = keywords(action['attacker'])
            if before.get('first_damage_step'):
                if 'First strike' in source:
                    seen.add('first-strike-allocation')
                if 'Double strike' in source:
                    seen.add('double-strike-early-allocation')
            elif 'Double strike' in source and action['attacker'] in before.get('early_participants', []):
                seen.add('double-strike-normal-allocation')
            if action['kind'] == 'AssignPlayer':
                seen.add('trample-player-allocation')
                if 'Deathtouch' in source:
                    seen.add('deathtouch-trample-player-allocation')
                    group = next(c for c in before['combat'] if c['attacker'] == action['attacker'])
                    if len(group['blockers']) > 1:
                        seen.add('deathtouch-trample-multiple-blockers')
        if before.get('first_damage_step') and not after.get('first_damage_step'):
            before_ids = {c['id'] for board in before['boards'] for c in board}
            after_ids = {c['id'] for board in after['boards'] for c in board}
            if before_ids - after_ids:
                seen.add('early-state-based-removal')
            if after['phase'] == 'Damage':
                seen.add('surviving-normal-step-choices')
            for group in before['combat']:
                if (group['blocked'] and group['blockers'] and
                    not (set(group['blockers']) & after_ids) and group['attacker'] in after_ids and
                    'Double strike' in keywords(group['attacker'])):
                    seen.add('double-strike-after-last-blocker-removal')
        if before['phase'] in ('Block', 'Damage'):
            for player in (0, 1):
                if after['life'][player] > before['life'][player]:
                    seen.add('lifelink-life-gain')
                    if after['outcome'] and after['outcome']['reason'] == 'Life':
                        seen.add('lifelink-with-lethal-combat')
                dead = set(after['zones'][player]['graveyard']) - set(before['zones'][player]['graveyard'])
                for cid in dead:
                    if 'Lifelink' in keywords(cid) and after['life'][player] > before['life'][player]:
                        seen.add('lifelink-on-dying-creature')
                    if scenario['cards'][cid] == 'Brawn' and before.get('first_damage_step'):
                        seen.add('graveyard-trample-grant-between-steps')
        if action['kind'] == 'Mulligan':
            seen.add('mulligan-declaration')
            mulligans[action['player']] += 1
            if mulligans[action['player']] > 1:
                seen.add('successive-mulligans')
        if action.get('shuffles'):
            seen.add('explicit-mulligan-permutations')
        if action['kind'] == 'Bottom':
            seen.add('mulligan-bottom')
        if action['kind'] in ('Cast', 'CastPaid', 'CastTargeted') and action.get('payment'):
            seen.add('explicit-colored-payment')
        if action.get('expect') == 'rejected':
            seen.add({'PlayLand': 'land-limit-rejection', 'Cast': 'unaffordable-cast-rejection', 'CastPaid': 'unaffordable-cast-rejection',
                      'CastTargeted': 'unaffordable-cast-rejection',
                      'Attack': 'sick-attack-rejection', 'Block': 'flying-block-rejection',
                      'Activate': 'activation-rejection', 'ActivateMana': 'mana-activation-rejection'}[action['kind']])
        if action['kind'] == 'Discard':
            seen.add('cleanup-discard')
        if any(len(c['blockers']) > 1 for c in before['combat']):
            seen.add('multiple-blockers')
            if any(sum(v > 0 for v in c['assigned']) > 1 for c in before['combat']):
                seen.add('distributed-combat-damage')
        if all(len(after['zones'][p]['graveyard']) > len(before['zones'][p]['graveyard']) for p in (0, 1)):
            if after['outcome'] is None:
                seen.add('simultaneous-creature-deaths')
        for p in (0, 1):
            prior = {c['id']: c for c in before['boards'][p]}
            for card in after['boards'][p]:
                old = prior.get(card['id'])
                if old and old['tapped'] and not card['tapped']:
                    seen.add('untap')
                if old and card['card'] not in _LANDS and old['summoning_sick'] and not card['summoning_sick']:
                    seen.add('summoning-eligibility')
                if (old and after['turn'] > before['turn'] and old.get('effective') != card.get('effective')
                        and old.get('effective') is not None and card.get('effective') is not None):
                    seen.add('temporary-effect-expiration')
                if old and old['damage'] > 0 and card['damage'] == 0:
                    seen.add('cleanup-damage')
    outcome = states[-1]['outcome']
    if outcome:
        seen.add('lethal' if outcome['reason'] == 'Life' else 'deck-out' if outcome['reason'] == 'EmptyLibrary' else 'concession')
    return sorted(seen)
