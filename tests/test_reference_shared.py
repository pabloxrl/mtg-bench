"""Protocol-v4 ledger checks from an actual complete Rust game.

These test conversion and validation only; native reference execution is a
separate mandatory integration check.
"""
from copy import deepcopy
from pathlib import Path
import subprocess
import unittest

from references.protocol import validate
from references.rust_trace import read_trace
from references.scenario import compile_trace

ROOT = Path(__file__).resolve().parents[1]


class SharedReferenceTraceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        run = subprocess.run(
            ['cargo', 'run', '--quiet', '-p', 'mtg-engine', '--example', 'reference_trace',
             '--', '1', 'triggered_internal', 'effects_internal'],
            cwd=ROOT, check=True, capture_output=True, text=True)
        states, actions = read_trace(run.stdout)
        cls.scenario = compile_trace('shared-ledger-regression', states, actions)

    def test_complete_real_trace_and_disappeared_sources(self):
        scenario = self.scenario
        validate(scenario)
        self.assertEqual(scenario['version'], 4)
        self.assertIsNotNone(scenario['checkpoints'][-1]['outcome'])
        disappeared = []
        for index, action in enumerate(scenario['actions']):
            if action['kind'] != 'PlaceTrigger':
                continue
            before = scenario['checkpoints'][index]
            after = scenario['checkpoints'][index + 1]
            board = {p['id'] for seat in before['boards'] for p in seat}
            if action['card'] not in board:
                disappeared.append(action['card'])
                self.assertEqual(after['stack'][-1]['card'], action['card'])
                self.assertTrue(after['stack'][-1]['trigger'])
        self.assertTrue(disappeared)

    def test_tokens_are_new_objects_and_never_physical_grave_cards(self):
        scenario = self.scenario
        identities = set(scenario['tokens'])
        self.assertTrue(identities)
        self.assertTrue(identities.isdisjoint(scenario['cards']))
        gone = set()
        prior = set()
        counters = []
        for state in scenario['checkpoints']:
            board = {p['id']: p for seat in state['boards'] for p in seat}
            current = identities.intersection(board)
            gone.update(prior - current)
            for identity in current:
                self.assertEqual(board[identity]['card'], scenario['tokens'][identity]['definition'])
                self.assertEqual(board[identity]['token'], scenario['tokens'][identity]['definition'])
            for seat in state['zones']:
                self.assertTrue(identities.isdisjoint(seat['graveyard']))
            counters.extend(p['counters'] for p in board.values())
            prior = current
        self.assertTrue(gone)
        self.assertGreater(max(counters), 0)

    def test_live_same_controller_order_is_distinct_from_capture_order(self):
        run = subprocess.run(
            ['cargo', 'run', '--quiet', '-p', 'mtg-engine', '--example', 'reference_trace',
             '--', '121', 'triggered_internal', 'effects_internal', 'shared-effects'],
            cwd=ROOT, check=True, capture_output=True, text=True)
        scenario = compile_trace('same-controller-order', *read_trace(run.stdout))
        validate(scenario)
        choices = []
        for index, action in enumerate(scenario['actions']):
            if action['kind'] != 'PlaceTrigger':
                continue
            before = scenario['checkpoints'][index]
            pending = [t for t in before['pending'] if t['controller'] == action['player']]
            if len(pending) > 1:
                self.assertIsNone(before['outcome'])
                after = scenario['checkpoints'][index + 1]
                self.assertEqual(after['stack'][-1]['card'], action['card'])
                choices.append(action['card'] != pending[0]['card'])
        self.assertIn(True, choices)

    def test_future_token_and_mismatched_event_are_rejected(self):
        scenario = deepcopy(self.scenario)
        identity, token = next(iter(scenario['tokens'].items()))
        scenario['actions'][0] = dict(kind='Attack', player=token['controller'], card=identity)
        with self.assertRaisesRegex(ValueError, 'unknown copy'):
            validate(scenario)
        scenario = deepcopy(self.scenario)
        trigger = next(a for a in scenario['actions'] if a['kind'] == 'PlaceTrigger')
        trigger['event'] = 'Dies' if trigger['event'] == 'EntersBattlefield' else 'EntersBattlefield'
        with self.assertRaisesRegex(ValueError, 'Trigger event'):
            validate(scenario)
