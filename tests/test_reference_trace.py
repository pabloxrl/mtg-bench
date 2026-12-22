import unittest
from references.rust_trace import parse_debug, read_trace


class RustTraceTests(unittest.TestCase):
    def test_nested_state_and_option(self):
        self.assertEqual(parse_debug('Game { hand: [Card(0)], outcome: Some(Outcome { winner: One }) }'),
                         {'type': 'Game', 'hand': [{'type': 'Card', 'value': 0}],
                          'outcome': {'type': 'Outcome', 'winner': 'One'}})

    def test_ability_payload_tuple(self):
        self.assertEqual(parse_debug('Some((17, Program { second: None }))'),
                         (17, {'type': 'Program', 'second': None}))

    def test_corruption_rejected(self):
        for text in ['Game { x: 1, x: 2 }', 'Game { x: 1', 'Card(1) trailing', '[]!']:
            with self.subTest(text=text), self.assertRaises(ValueError):
                parse_debug(text)

    def test_effective_observations_are_runtime_records(self):
        trace = ('mtg-bench-debug-trace-v2\n'
                 'state\tGame { outcome: Some(Outcome { winner: One }) }\t'
                 '[Effective { id: 2, power: -1, toughness: 4, flying: true }]\ncomplete\n')
        states, actions = read_trace(trace)
        self.assertEqual(actions, [])
        self.assertEqual(states[0]['effective'][0]['power'], -1)
        self.assertTrue(states[0]['effective'][0]['flying'])
        for malformed in [trace.replace('flying: true', 'flying: 1'),
                          trace.replace(', toughness: 4', ''),
                          trace.replace('\t[Effective', '\t[Effective { id: 2, power: 0, toughness: 1, flying: false }, Effective')]:
            with self.subTest(trace=malformed), self.assertRaises(ValueError):
                read_trace(malformed)

    def test_completion_required(self):
        for text in ['mtg-bench-debug-trace-v1\nstate\tGame { outcome: None }\n',
                     'mtg-bench-debug-trace-v1\nstate\tGame { outcome: None }\ncomplete\n']:
            with self.assertRaises(ValueError):
                read_trace(text)


if __name__ == '__main__':
    unittest.main()
