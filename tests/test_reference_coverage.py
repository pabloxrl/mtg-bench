import unittest
from references.coverage import coverage


class CoverageTests(unittest.TestCase):
    def test_final_assignment_counts_even_when_resolution_clears_combat(self):
        def state(assigned):
            return dict(turn=1, phase='Damage', life=[20, 20], boards=[[], []], zones=[{'graveyard': []}, {'graveyard': []}],
                        combat=[dict(blockers=['b1', 'b2'], assigned=assigned)] if assigned is not None else [],
                        outcome=None)
        scenario = {'cards': {'a': 'Grizzly Bears'}, 'actions': [dict(kind='Assign', attacker='a', blocker='b1'),
                                dict(kind='Assign', attacker='a', blocker='b2')],
                    'checkpoints': [state([0, 0]), state([1, 0]), state(None)]}
        self.assertIn('distributed-combat-damage', coverage(scenario))
        scenario['actions'][1]['blocker'] = 'b1'
        self.assertNotIn('distributed-combat-damage', coverage(scenario))
