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

    def test_temporary_coverage_requires_observed_characteristic_changes(self):
        from copy import deepcopy
        def state(power, flying, turn=1, stack=True):
            card = dict(id='b', card='Grizzly Bears', tapped=False,
                        summoning_sick=False, damage=0,
                        effective=dict(power=power, toughness=power, flying=flying))
            return dict(turn=turn, phase='Main1', life=[20, 20], boards=[[card], []],
                        zones=[dict(graveyard=[], library=[]), dict(graveyard=[], library=[])],
                        combat=[], outcome=None, mana=[[0]*6, [0]*6],
                        priority=dict(passed=True),
                        stack=[dict(card='s', controller=0, targets=[dict(card='b')])] if stack else [])
        scenario = dict(version=2, cards=dict(b='Grizzly Bears', s='Mighty Leap'),
                        actions=[dict(kind='Pass')],
                        checkpoints=[state(2, False), state(4, True, stack=False)])
        observed = coverage(scenario)
        self.assertIn('temporary-power-toughness-2', observed)
        self.assertIn('temporary-flying', observed)
        unchanged = deepcopy(scenario)
        unchanged['checkpoints'][1]['boards'] = deepcopy(unchanged['checkpoints'][0]['boards'])
        self.assertNotIn('temporary-power-toughness-2', coverage(unchanged))
        self.assertNotIn('temporary-flying', coverage(unchanged))
        scenario['actions'].append(dict(kind='Pass'))
        scenario['checkpoints'].append(state(2, False, turn=2, stack=False))
        self.assertIn('temporary-effect-expiration', coverage(scenario))

    def test_filtered_target_becoming_illegal_is_not_destruction(self):
        from copy import deepcopy
        before = dict(turn=1, phase='Main1', life=[20,20],
                      boards=[[dict(id='b', card='Grizzly Bears', tapped=False,
                                    summoning_sick=False, damage=0,
                                    effective=dict(power=2,toughness=2,flying=False))], []],
                      zones=[dict(graveyard=[],library=[]),dict(graveyard=[],library=[])],
                      combat=[],outcome=None,mana=[[0]*6,[0]*6],priority=dict(passed=True),
                      stack=[dict(card='s',controller=0,targets=[dict(card='b')])])
        after = deepcopy(before)
        after['stack'] = []
        scenario = dict(version=2,cards=dict(b='Grizzly Bears',s='Plummet'),
                        actions=[dict(kind='Pass')],checkpoints=[before,after])
        self.assertIn('all-targets-illegal', coverage(scenario))
        self.assertNotIn('destroy-flying', coverage(scenario))
        before['boards'][0][0]['effective']['flying'] = True
        after['boards'][0] = []
        self.assertIn('destroy-flying', coverage(scenario))
        self.assertNotIn('all-targets-illegal', coverage(scenario))
