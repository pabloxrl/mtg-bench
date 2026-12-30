"""Exercise the exact checkpoint/normalization implementation used by live JVM runs."""
from copy import deepcopy
import unittest
from references.live import compare_live
from references.compare import ComparisonFailure
from references.receipts import receipt


class LiveComparisonTests(unittest.TestCase):
    def setUp(self):
        zones = {'hand': ['b', 'a'], 'library': ['c', 'd'], 'graveyard': []}
        state = {'phase': 'Main1', 'turn': 1, 'active': 0, 'actor': 0,
                 'life': [20, 20], 'zones': [deepcopy(zones), deepcopy(zones)],
                 'boards': [[], []], 'combat': [], 'outcome': None}
        end = deepcopy(state)
        end['outcome'] = {'winner': 0, 'reason': 'Life'}
        self.scenario = {'actions': [{'kind': 'Pass'}], 'checkpoints': [state, end]}
        observed = {'action_prefix_length': 0, 'active': 0, 'turn': 1, 'step': 'PRECOMBAT_MAIN',
                    'seats': [dict(zones, life=20, board=[]) for _ in range(2)], 'combat': []}
        terminal = deepcopy(observed)
        terminal['action_prefix_length'] = 1
        self.raw = {'status': 'executed', 'action_prefix_length': 1,
                    'raw_checkpoints': [observed], 'terminal': terminal, 'winner': 0, 'reason': 'Life'}

    def test_explicit_priority_pool_and_stack_are_compared(self):
        self.scenario['version'] = 2
        for state in self.scenario['checkpoints']:
            state.update(priority_point='BeginningCombat', actor=1,
                         priority={'active': 0, 'holder': 1, 'passed': True},
                         mana=[[0, 0, 0, 1, 0, 0], [0]*6],
                         stack=[{'card': 'a', 'controller': 0, 'targets': [{'player': 1}]}])
        for observed in self.raw['raw_checkpoints'] + [self.raw['terminal']]:
            observed.update(step='BEGIN_COMBAT', actor=1,
                            priority=deepcopy(self.scenario['checkpoints'][0]['priority']),
                            mana=deepcopy(self.scenario['checkpoints'][0]['mana']),
                            stack=deepcopy(self.scenario['checkpoints'][0]['stack']))
        self.assertEqual(compare_live(self.scenario, self.raw, 'xmage')['status'], 'matched')
        for field, value in [('actor', 0), ('priority', {'active': 0, 'holder': 1, 'passed': False}),
                             ('mana', [[0]*6, [0]*6]),
                             ('stack', [{'card': 'a', 'controller': 0, 'targets': [{'player': 0}]}])]:
            with self.subTest(field=field):
                changed = deepcopy(self.raw)
                changed['raw_checkpoints'][0][field] = value
                result = compare_live(self.scenario, changed, 'xmage')
                self.assertEqual(result['status'], 'diverged')
                self.assertEqual(result['first_divergence']['checkpoint'], 0)

    def test_shared_pending_and_counter_observations_are_not_dropped(self):
        self.scenario['version'] = 4
        permanent = dict(id='a', card='Soldier', token='Soldier', counters=1,
                         tapped=False, summoning_sick=True, damage=0)
        pending = [dict(card='b', controller=0, event='Dies')]
        for state in self.scenario['checkpoints']:
            state.update(pending=deepcopy(pending), stack=[], mana=[[0]*6, [0]*6],
                         priority_point=None)
            state['boards'][0] = [deepcopy(permanent)]
        for observed in self.raw['raw_checkpoints'] + [self.raw['terminal']]:
            observed.update(pending=deepcopy(pending), stack=[], mana=[[0]*6, [0]*6], actor=0)
            observed['seats'][0]['board'] = [deepcopy(permanent)]
        self.assertEqual(compare_live(self.scenario, self.raw, 'xmage')['status'], 'matched')
        for mutation in ('pending', 'counters', 'token'):
            changed = deepcopy(self.raw)
            state = changed['raw_checkpoints'][0]
            if mutation == 'pending':
                state['pending'] = []
            elif mutation == 'counters':
                state['seats'][0]['board'][0]['counters'] = 0
            else:
                state['seats'][0]['board'][0]['token'] = None
            with self.subTest(mutation=mutation):
                self.assertEqual(compare_live(self.scenario, changed, 'xmage')['status'], 'diverged')

    def test_live_first_divergence_and_outcome(self):
        self.assertEqual(compare_live(self.scenario, self.raw, 'xmage')['status'], 'matched')
        self.raw['raw_checkpoints'][0]['seats'][0]['life'] = 19
        divergence = compare_live(self.scenario, self.raw, 'xmage')['first_divergence']
        self.assertEqual(divergence['checkpoint'], 0)
        self.assertEqual(divergence['action_prefix'], [])
        self.assertEqual(divergence['differences'][0]['field'], '$.players[0].life')
        self.raw['raw_checkpoints'][0]['seats'][0]['life'] = 20
        self.raw['winner'] = 1
        self.assertEqual(compare_live(self.scenario, self.raw, 'xmage')['first_divergence']['differences'][0]['field'], '$.outcome.winner')

    def test_outcome_mutation_survives_existing_state_divergence_and_receipt(self):
        self.raw['terminal']['combat'] = [{'attacker': 'a', 'blockers': [], 'blocked': False}]
        baseline = compare_live(self.scenario, self.raw, 'xmage')
        self.scenario['checkpoints'][-1]['outcome'] = {'winner': 1, 'reason': 'EmptyLibrary'}
        mutated = compare_live(self.scenario, self.raw, 'xmage')
        self.assertEqual(baseline['first_divergence'], mutated['first_divergence'])
        self.assertEqual(baseline['outcome_differences'], [])
        self.assertEqual({d['field'] for d in mutated['outcome_differences']},
                         {'$.outcome.winner', '$.outcome.reason'})
        report = {'scenario': 'synthetic', 'kind': 'unit', 'actions': 1, 'coverage': [],
                  'engines': {'xmage': baseline}}
        before = receipt(report)
        report['engines']['xmage'] = mutated
        self.assertNotEqual(before, receipt(report))

    def test_required_main_checkpoint_and_completion(self):
        self.raw['raw_checkpoints'] = []
        with self.assertRaisesRegex(ComparisonFailure, 'missing synchronized'):
            compare_live(self.scenario, self.raw, 'xmage')
        self.raw['action_prefix_length'] = 0
        with self.assertRaisesRegex(ComparisonFailure, 'incomplete'):
            compare_live(self.scenario, self.raw, 'xmage')

    def test_order_normalization_preserves_library(self):
        self.raw['raw_checkpoints'][0]['seats'][0]['hand'] = ['a', 'b']
        self.assertEqual(compare_live(self.scenario, self.raw, 'xmage')['status'], 'matched')
        self.raw['raw_checkpoints'][0]['seats'][0]['library'] = ['d', 'c']
        self.assertEqual(compare_live(self.scenario, self.raw, 'xmage')['status'], 'diverged')

    def test_haste_control_history_survives_normalization(self):
        board = [dict(id='mountain', card='Mountain', tapped=False, damage=0,
                      summoning_sick=False),
                 dict(id='goblin', card='Raging Goblin', tapped=False, damage=0,
                      summoning_sick=True)]
        for state in self.scenario['checkpoints']:
            state['boards'][0] = deepcopy(board)
        for state in self.raw['raw_checkpoints'] + [self.raw['terminal']]:
            state['seats'][0]['board'] = deepcopy(board)
            # Native lands also carry control history; it has no creature restriction.
            state['seats'][0]['board'][0]['summoning_sick'] = True
        self.assertEqual(compare_live(self.scenario, self.raw, 'xmage')['status'], 'matched')
        self.raw['raw_checkpoints'][0]['seats'][0]['board'][1]['summoning_sick'] = False
        result = compare_live(self.scenario, self.raw, 'xmage')
        self.assertEqual(result['first_divergence']['checkpoint'], 0)
        self.assertTrue(any(d['field'].endswith('.summoning_sick')
                            for d in result['first_divergence']['differences']))

    def test_effective_characteristics_are_compared_without_recomputation(self):
        card = dict(id='b', card='Grizzly Bears', tapped=False, damage=0,
                    summoning_sick=False, effective=dict(power=5, toughness=5, flying=True))
        for state in self.scenario['checkpoints']:
            state['boards'][0] = [deepcopy(card)]
        for state in self.raw['raw_checkpoints'] + [self.raw['terminal']]:
            state['seats'][0]['board'] = [deepcopy(card)]
        self.assertEqual(compare_live(self.scenario, self.raw, 'xmage')['status'], 'matched')
        for field, value in [('power', 2), ('toughness', 2), ('flying', False)]:
            changed = deepcopy(self.raw)
            changed['raw_checkpoints'][0]['seats'][0]['board'][0]['effective'][field] = value
            result = compare_live(self.scenario, changed, 'xmage')
            self.assertEqual(result['first_divergence']['checkpoint'], 0)
            self.assertEqual(result['first_divergence']['differences'][0]['field'],
                             '$.players[0].board[0].effective.' + field)

    def test_damage_step_identity_and_between_step_checkpoint(self):
        early = dict(self.scenario['checkpoints'][0], phase='Damage', first_damage_step=True)
        normal = dict(early, first_damage_step=False)
        self.scenario['actions'] = [{'kind': 'Assign'}, {'kind': 'AssignPlayer'}]
        self.scenario['checkpoints'] = [early, normal, self.scenario['checkpoints'][-1]]
        self.raw['action_prefix_length'] = self.raw['terminal']['action_prefix_length'] = 2
        observed = self.raw['raw_checkpoints'][0]
        observed.update(step='FIRST_COMBAT_DAMAGE', before_damage=True, first_damage_step=True)
        with self.assertRaisesRegex(ComparisonFailure, r'\[1\]'):
            compare_live(self.scenario, self.raw, 'xmage')
        second = deepcopy(observed)
        second.update(action_prefix_length=1, step='COMBAT_DAMAGE', first_damage_step=False)
        self.raw['raw_checkpoints'].append(second)
        self.assertEqual(compare_live(self.scenario, self.raw, 'xmage')['status'], 'matched')
        second['first_damage_step'] = True
        result = compare_live(self.scenario, self.raw, 'xmage')
        self.assertEqual(result['first_divergence']['checkpoint'], 1)
        self.assertEqual(result['first_divergence']['differences'][0]['field'], '$.first_damage_step')

    def test_early_lethal_native_phase_is_terminal_not_another_allocation(self):
        self.scenario['checkpoints'][-1]['phase'] = 'Main2'
        self.raw['terminal']['step'] = 'FIRST_COMBAT_DAMAGE'
        self.assertEqual(compare_live(self.scenario, self.raw, 'xmage')['status'], 'matched')
        self.raw['terminal']['combat'] = [{'attacker': 'a', 'blockers': [], 'blocked': True}]
        result = compare_live(self.scenario, self.raw, 'xmage')
        self.assertEqual(result['first_divergence']['checkpoint'], 1)
        self.assertEqual(result['first_divergence']['differences'][0]['field'], '$.combat.length')

    def test_terminal_combat_not_discarded(self):
        self.raw['terminal']['combat'] = [{'attacker': 'a', 'blockers': [], 'blocked': False}]
        self.assertEqual(compare_live(self.scenario, self.raw, 'xmage')['first_divergence']['checkpoint'], 1)

    def test_post_declaration_checkpoint_required(self):
        self.scenario['actions'] = [{'kind': 'FinishAttacks'}, {'kind': 'FinishBlocks'}, {'kind': 'Pass'}]
        state = self.scenario['checkpoints'][0]
        self.scenario['checkpoints'] = [state, dict(state, phase='Block', actor=1), dict(state, phase='Damage'), self.scenario['checkpoints'][-1]]
        self.raw['action_prefix_length'] = self.raw['terminal']['action_prefix_length'] = 3
        with self.assertRaisesRegex(ComparisonFailure, r'\[1, 2\]'):
            compare_live(self.scenario, self.raw, 'xmage')


if __name__ == '__main__':
    unittest.main()
