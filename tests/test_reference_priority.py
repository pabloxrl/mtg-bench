"""Exercise the explicit protocol against the actual compiled Rust engine."""
from copy import deepcopy
from pathlib import Path
import subprocess
import unittest

from references.rust_trace import parse_debug, read_trace
from references.scenario import compile_trace
from references.protocol import validate

ROOT = Path(__file__).resolve().parents[1]


class PriorityTraceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        run = subprocess.run(['cargo', 'run', '--quiet', '--locked', '-p', 'mtg-engine',
                              '--example', 'reference_trace', '--', '3', 'stack_internal', 'stack_internal'],
                             cwd=ROOT, text=True, capture_output=True, check=True)
        states, actions = read_trace(run.stdout)
        cls.states, cls.raw_actions = states, actions
        cls.scenario = compile_trace('priority-mirror', states, actions)

    def test_complete_trace_preserves_every_priority_choice_and_stack_copy(self):
        scenario = self.scenario
        validate(scenario)
        self.assertEqual(scenario['version'], 2)
        self.assertEqual(len(scenario['actions']), len(self.raw_actions))
        self.assertEqual(len(scenario['checkpoints']), len(self.states))
        self.assertGreater(max(len(c['stack']) for c in scenario['checkpoints']), 1)
        self.assertIsNotNone(scenario['checkpoints'][-1]['outcome'])
        for i, action in enumerate(scenario['actions']):
            before, after = scenario['checkpoints'][i:i+2]
            self.assertEqual(action['player'], before['actor'])
            if action['kind'] in ('CastPaid', 'CastTargeted'):
                self.assertEqual(after['stack'][-1]['card'], action['card'])
                self.assertEqual(after['stack'][-1]['targets'], action['targets'])
                self.assertEqual(len(after['stack']), len(before['stack']) + 1)
                self.assertEqual(after['actor'], before['actor'])
            elif action['kind'] == 'ActivateMana':
                self.assertEqual(after['stack'], before['stack'])
                self.assertEqual(after['actor'], before['actor'])
                self.assertEqual(sum(after['mana'][action['player']]), sum(before['mana'][action['player']]) + 1)
            elif len(after['stack']) < len(before['stack']):
                self.assertEqual(action['kind'], 'Pass')
                self.assertEqual(after['stack'], before['stack'][:-1])

    def test_corrupted_payment_and_target_shapes_fail_closed(self):
        index = next(i for i, a in enumerate(self.scenario['actions']) if a['kind'] == 'CastTargeted')
        for payment in ([1], [False, 0, 0, 0, 0, 0], [0, 0, 0, 65536, 0, 0]):
            scenario = deepcopy(self.scenario)
            scenario['actions'][index]['payment'] = payment
            with self.assertRaises(ValueError):
                validate(scenario)
        for targets in ([], [{'player': 2}], [{'player': True}], [{'card': 'missing'}]):
            scenario = deepcopy(self.scenario)
            scenario['actions'][index]['targets'] = targets
            with self.assertRaises(ValueError):
                validate(scenario)

    def test_combat_rejection_probes_use_declaration_windows(self):
        run = subprocess.run(['cargo', 'run', '--quiet', '--locked', '-p', 'mtg-engine',
                              '--example', 'reference_trace', '--', '6', 'flying', 'reach',
                              'combat-probes'], cwd=ROOT, text=True, capture_output=True, check=True)
        states, actions = read_trace(run.stdout)
        scenario = compile_trace('combat-probes', states, actions)
        probes = set()
        for i, action in enumerate(scenario['actions']):
            if action.get('expect') != 'rejected':
                continue
            before, after = scenario['checkpoints'][i:i+2]
            self.assertIsNone(before['priority_point'])
            self.assertEqual(before, after)
            self.assertEqual(action['player'], before['actor'])
            probes.add(action['kind'])
        self.assertEqual(probes, {'Attack', 'Block'})

    def test_second_damage_priority_survives_first_strike_mutual_death(self):
        run = subprocess.run(['cargo', 'run', '--quiet', '--locked', '-p', 'mtg-engine',
                              '--example', 'reference_trace', '--', '1', 'strike', 'strike'],
                             cwd=ROOT, text=True, capture_output=True, check=True)
        states, actions = read_trace(run.stdout)
        scenario = compile_trace('strike-priority', states, actions)
        checkpoints = scenario['checkpoints']
        index = next(i for i, state in enumerate(checkpoints)
                     if state['priority_point'] == 'AfterFirstDamage' and not state['combat'])
        for offset, point in enumerate(('AfterFirstDamage', 'AfterFirstDamage',
                                        'AfterDamage', 'AfterDamage', 'EndCombat')):
            self.assertEqual(checkpoints[index + offset]['priority_point'], point)
            self.assertEqual(scenario['actions'][index + offset]['kind'], 'Pass')
            self.assertEqual(checkpoints[index + offset]['actor'],
                             checkpoints[index]['active'] if offset % 2 == 0
                             else 1 - checkpoints[index]['active'])

    def test_multi_target_debug_and_draw_are_lossless(self):
        raw = parse_debug('Two(Creature(17), Player(One))')
        self.assertEqual(raw, {'type': 'Two', 'values': [
            {'type': 'Creature', 'value': 17}, {'type': 'Player', 'value': 'One'}]})
        self.assertEqual(parse_debug('Outcome { winner: None, reason: Life }'),
                         {'type': 'Outcome', 'winner': None, 'reason': 'Life'})
        with self.assertRaises(ValueError):
            parse_debug('Some(One, Two)')

    def test_spell_fixture_complete_trace_retains_draw_and_targeted_casts(self):
        run = subprocess.run(['cargo', 'run', '--quiet', '--locked', '-p', 'mtg-engine',
                              '--example', 'reference_trace', '--', '3', 'spells_internal', 'spells_internal', 'spell-effects'],
                             cwd=ROOT, text=True, capture_output=True, check=True)
        states, actions = read_trace(run.stdout)
        scenario = compile_trace('spells-mirror', states, actions)
        validate(scenario)
        self.assertEqual(len(scenario['actions']), len(actions))
        self.assertEqual(len(scenario['checkpoints']), len(states))
        self.assertIsNotNone(scenario['checkpoints'][-1]['outcome'])
        cast_names = {scenario['cards'][a['card']] for a in scenario['actions']
                      if a['kind'] in ('CastPaid', 'CastTargeted')}
        self.assertTrue(cast_names & {'Divination', 'Concentrate'})
        self.assertTrue(cast_names & {'Giant Growth', 'Titanic Growth', 'Jump', 'Mighty Leap'})

    def test_activated_fixture_tracks_abilities_without_moving_source_cards(self):
        run = subprocess.run(['cargo', 'run', '--quiet', '--locked', '-p', 'mtg-engine',
                              '--example', 'reference_trace', '--', '42', 'activated_internal',
                              'activated_internal', 'activation-probes'],
                             cwd=ROOT, text=True, capture_output=True, check=True)
        states, actions = read_trace(run.stdout)
        scenario = compile_trace('activated-mirror', states, actions)
        validate(scenario)
        self.assertEqual(scenario['version'], 3)
        self.assertIsNotNone(scenario['checkpoints'][-1]['outcome'])
        activated = {scenario['cards'][a['card']] for a in scenario['actions'] if a['kind'] == 'Activate'}
        self.assertEqual(activated, {'Llanowar Elves', 'Elvish Mystic', 'Prodigal Sorcerer',
                                    'Prodigal Pyromancer', 'Archivist', 'Azure Mage'})
        probes = [i for i, action in enumerate(scenario['actions']) if action.get('expect') == 'rejected']
        self.assertEqual(len(probes), 3)
        for i in probes:
            self.assertEqual(scenario['checkpoints'][i], scenario['checkpoints'][i + 1])
        independent = False
        for i, action in enumerate(scenario['actions']):
            before, after = scenario['checkpoints'][i:i+2]
            if action['kind'] == 'Activate' and not action.get('expect'):
                self.assertEqual(after['actor'], before['actor'])
                self.assertEqual(before['zones'], after['zones'])
                if scenario['cards'][action['card']] in ('Llanowar Elves', 'Elvish Mystic'):
                    self.assertEqual(before['stack'], after['stack'])
                else:
                    self.assertTrue(after['stack'][-1]['ability'])
                    self.assertEqual(after['stack'][-1]['card'], action['card'])
            independent |= any(entry.get('ability') and not any(entry['card'] in z['board'] for z in after['zones'])
                               for entry in after['stack'])
        self.assertTrue(independent)
