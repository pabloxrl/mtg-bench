"""Describe exercised transitions; this measures scenarios, never formal proof."""

import json
from references.scenario import SOURCE

_CARD_KEYWORDS = {r['gameplay']['name']: set(r['gameplay'].get('keywords', []))
                  for r in json.loads(SOURCE.read_text())['cards']}
_LANDS = {r['gameplay']['name'] for r in json.loads(SOURCE.read_text())['cards']
          if r['gameplay']['type_line'].startswith('Basic Land — ')}


def coverage(scenario):
    seen = set()
    assigned_to = {}
    mulligans = [0, 0]
    states = scenario['checkpoints']
    for index, action in enumerate(scenario['actions']):
        before, after = states[index:index+2]
        if action['kind'] == 'Attack' and action.get('expect') != 'rejected':
            name = scenario['cards'][action['card']]
            keywords = _CARD_KEYWORDS[name]
            old = next(c for c in before['boards'][action['player']] if c['id'] == action['card'])
            new = next(c for c in after['boards'][action['player']] if c['id'] == action['card'])
            if 'Flying' in keywords:
                seen.add('flying-attack')
            if 'Vigilance' in keywords and not new['tapped']:
                seen.add('vigilance-untapped-attack')
            if 'Haste' in keywords and old['summoning_sick']:
                seen.add('haste-sick-attack')
        if action['kind'] == 'Block' and action.get('expect') != 'rejected':
            attacker = _CARD_KEYWORDS[scenario['cards'][action['attacker']]]
            blocker = _CARD_KEYWORDS[scenario['cards'][action['blocker']]]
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
        if action['kind'] == 'Mulligan':
            seen.add('mulligan-declaration')
            mulligans[action['player']] += 1
            if mulligans[action['player']] > 1:
                seen.add('successive-mulligans')
        if action.get('shuffles'):
            seen.add('explicit-mulligan-permutations')
        if action['kind'] == 'Bottom':
            seen.add('mulligan-bottom')
        if action['kind'] == 'Cast' and action.get('payment'):
            seen.add('explicit-colored-payment')
        if action.get('expect') == 'rejected':
            seen.add({'PlayLand': 'land-limit-rejection', 'Cast': 'unaffordable-cast-rejection',
                      'Attack': 'sick-attack-rejection', 'Block': 'flying-block-rejection'}[action['kind']])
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
                if old and old['damage'] > 0 and card['damage'] == 0:
                    seen.add('cleanup-damage')
    outcome = states[-1]['outcome']
    if outcome:
        seen.add('lethal' if outcome['reason'] == 'Life' else 'deck-out' if outcome['reason'] == 'EmptyLibrary' else 'concession')
    return sorted(seen)
