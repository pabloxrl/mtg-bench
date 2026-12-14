"""Exercise the exact checkpoint/normalization implementation used by live JVM runs."""
from copy import deepcopy
import unittest
from references.live import compare_live
from references.compare import ComparisonFailure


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
