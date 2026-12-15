"""Synchronized checkpoint selection and normalization used by the live runner."""
from references.compare import ComparisonFailure, differences


def canonical(seat):
    board = [dict(p) for p in seat['board']]
    for p in board:
        # Sickness affects creature attack/tap eligibility only in this closed pool.
        if p['card'] in ('Forest', 'Plains', 'Mountain'):
            p['summoning_sick'] = False
    return {'life': max(0, seat['life']), 'hand': sorted(seat['hand']),
            'library': seat['library'], 'graveyard': sorted(seat['graveyard']),
            'board': sorted(board, key=lambda p: p['id'])}



def compare_live(scenario, raw, engine):
    if raw.get('status') != 'executed' or raw['action_prefix_length'] != len(scenario['actions']):
        raise ComparisonFailure(f'{engine}: incomplete execution')
    required = {0, len(scenario['actions'])}
    for index, state in enumerate(scenario['checkpoints']):
        if state['phase'] in ('Main1', 'Main2'):
            required.add(index)
        elif index and state['phase'] == 'Damage' and scenario['checkpoints'][index-1].get('first_damage_step') != state.get('first_damage_step'):
            required.add(index)
        elif index and scenario['actions'][index-1]['kind'] in ('FinishAttacks', 'FinishBlocks'):
            if state['phase'] in ('Block', 'Damage'):
                required.add(index)
    observed_indices = {s['action_prefix_length'] for s in raw['raw_checkpoints']} | {raw['terminal']['action_prefix_length']}
    if required - observed_indices:
        raise ComparisonFailure(f'{engine}: missing synchronized checkpoints {sorted(required-observed_indices)}')
    divergent = None
    for observed in raw['raw_checkpoints'] + [raw['terminal']]:
        index = observed['action_prefix_length']
        expected = scenario['checkpoints'][index]
        want = [canonical(dict(expected['zones'][p], board=expected['boards'][p], life=expected['life'][p])) for p in range(2)]
        got = [canonical(seat) for seat in observed['seats']]
        native_phase = observed.get('step', observed.get('phase'))
        phase = {None: 'Mulligan', 'PRECOMBAT_MAIN': 'Main1', 'MAIN1': 'Main1',
                 'POSTCOMBAT_MAIN': 'Main2', 'MAIN2': 'Main2',
                 'DECLARE_ATTACKERS': 'Block', 'COMBAT_DECLARE_ATTACKERS': 'Block',
                 'DECLARE_BLOCKERS': 'Damage', 'COMBAT_DECLARE_BLOCKERS': 'Damage',
                 'COMBAT_DAMAGE': 'Main2', 'FIRST_COMBAT_DAMAGE': 'Main2',
                 'COMBAT_FIRST_STRIKE_DAMAGE': 'Main2', 'DRAW': 'Main1'}.get(native_phase)
        if observed.get('before_damage'):
            phase = 'Damage'
        if phase is None:
            raise ComparisonFailure(f'{engine}: unsupported checkpoint phase {native_phase}')
        def combat(values):
            return sorted([{'attacker': c['attacker'], 'blockers': sorted(c['blockers']),
                            'blocked': c['blocked']} for c in values], key=lambda c: c['attacker'])
        want = {'players': want, 'turn': expected['turn'], 'phase': expected['phase'],
                'active': expected['active'], 'actor': expected['actor'],
                'combat': combat(expected['combat'])}
        got = {'players': got, 'turn': observed['turn'] or 1, 'phase': phase,
               'active': observed['active'],
               'actor': 1-observed['active'] if phase == 'Block' else observed['active'],
               'combat': combat(observed['combat'])}
        if observed.get('before_damage'):
            want['first_damage_step'] = expected.get('first_damage_step', False)
            got['first_damage_step'] = observed['first_damage_step']
        diff = differences(want, got)
        if diff:
            divergent = {'checkpoint': index, 'action_prefix': scenario['actions'][:index], 'differences': diff}
            break
    reason = raw['reason']
    if engine == 'forge':
        reason = {'LifeReachedZero': 'Life', 'Milled': 'EmptyLibrary'}.get(reason)
    if reason is None or raw['winner'] not in (0, 1):
        raise ComparisonFailure(f'{engine}: unsupported terminal outcome')
    outcome_diff = differences(scenario['checkpoints'][-1]['outcome'],
                               {'winner': raw['winner'], 'reason': reason}, '$.outcome')
    if outcome_diff and divergent is None:
        divergent = {'checkpoint': len(scenario['actions']), 'action_prefix': scenario['actions'],
                     'differences': outcome_diff}
    return {'status': 'diverged' if divergent else 'matched',
                                 'winner': raw['winner'], 'reason': raw['reason'],
                                 'sampled_checkpoints': len(raw['raw_checkpoints'])+1,
                                 'first_divergence': divergent,
                                 'outcome_differences': outcome_diff}
