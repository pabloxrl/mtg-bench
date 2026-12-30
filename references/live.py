"""Synchronized checkpoint selection and normalization used by the live runner."""
from references.compare import ComparisonFailure, differences


def canonical(seat):
    board = [dict(p) for p in seat['board']]
    for p in board:
        # Sickness affects creature attack/tap eligibility only in this closed pool.
        if p['card'] in ('Forest', 'Plains', 'Mountain', 'Island'):
            p['summoning_sick'] = False
    return {'life': max(0, seat['life']), 'hand': sorted(seat['hand']),
            'library': seat['library'], 'graveyard': sorted(seat['graveyard']),
            'board': sorted(board, key=lambda p: p['id'])}



def compare_live(scenario, raw, engine):
    if raw.get('status') != 'executed' or raw['action_prefix_length'] != len(scenario['actions']):
        raise ComparisonFailure(f'{engine}: incomplete execution')
    explicit = scenario.get('version', 1) >= 2
    required = {0, len(scenario['actions'])}
    for index, state in enumerate(scenario['checkpoints']):
        if scenario.get('version', 1) >= 4 and state.get('pending'):
            required.add(index)
        elif explicit and (state.get('priority_point') is not None or state['phase'] in ('Main1', 'Main2')) and state.get('outcome') is None:
            required.add(index)
        elif not explicit and state['phase'] in ('Main1', 'Main2'):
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
        if explicit:
            windows = {'UPKEEP': 'Upkeep', 'DRAW': 'Draw',
                       'BEGIN_COMBAT': 'BeginningCombat', 'COMBAT_BEGIN': 'BeginningCombat',
                       'DECLARE_ATTACKERS': 'AfterAttackers', 'COMBAT_DECLARE_ATTACKERS': 'AfterAttackers',
                       'DECLARE_BLOCKERS': 'AfterBlockers', 'COMBAT_DECLARE_BLOCKERS': 'AfterBlockers',
                       'FIRST_COMBAT_DAMAGE': 'AfterFirstDamage', 'COMBAT_FIRST_STRIKE_DAMAGE': 'AfterFirstDamage',
                       'COMBAT_DAMAGE': 'AfterDamage', 'END_COMBAT': 'EndCombat', 'COMBAT_END': 'EndCombat',
                       'END_TURN': 'EndStep', 'END_OF_TURN': 'EndStep'}
            point = None if observed.get('before_damage') else windows.get(native_phase)
            # Compare actual rules windows; the Rust phase field retains the
            # last closed decision while a priority_point is open.
            phase = point or phase
            if (index == len(scenario['actions']) and native_phase == 'DRAW'
                    and raw['reason'] in ('EmptyLibrary', 'Milled')):
                # Failed draw ends the game before draw-step priority exists.
                phase = 'Main1'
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
        if explicit:
            want['phase'] = expected.get('priority_point') or expected['phase']
            got['actor'] = observed['actor']
            for field in ('stack', 'mana'):
                want[field] = expected[field]
                got[field] = observed[field]
            if scenario.get('version', 1) >= 4:
                # Trigger capture order is not a player choice. Compare the full
                # multiset here; chosen placement order is checked on the stack.
                key = lambda t: (t['controller'], t['card'], t['event'])
                want['pending'] = sorted(expected['pending'], key=key)
                got['pending'] = sorted(observed['pending'], key=key)
            # Pregame, pending-trigger and allocation callbacks have no priority owner.
            if expected['outcome'] is None and not expected.get('pending') and (expected.get('priority_point') is not None or expected['phase'] in ('Main1', 'Main2')):
                want['priority'] = expected['priority']
                got['priority'] = observed['priority']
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
