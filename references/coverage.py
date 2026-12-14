"""Describe exercised transitions; this measures scenarios, never formal proof."""


def coverage(scenario):
    seen = set()
    assigned_to = {}
    mulligans = [0, 0]
    states = scenario['checkpoints']
    for index, action in enumerate(scenario['actions']):
        before, after = states[index:index+2]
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
            seen.add('land-limit-rejection' if action['kind'] == 'PlayLand' else 'unaffordable-cast-rejection')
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
                if old and card['card'] not in ('Forest', 'Plains') and old['summoning_sick'] and not card['summoning_sick']:
                    seen.add('summoning-eligibility')
                if old and old['damage'] > 0 and card['damage'] == 0:
                    seen.add('cleanup-damage')
    outcome = states[-1]['outcome']
    if outcome:
        seen.add('lethal' if outcome['reason'] == 'Life' else 'deck-out' if outcome['reason'] == 'EmptyLibrary' else 'concession')
    return sorted(seen)
