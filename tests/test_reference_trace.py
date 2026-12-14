import unittest
from references.rust_trace import parse_debug, read_trace


class RustTraceTests(unittest.TestCase):
    def test_nested_state_and_option(self):
        self.assertEqual(parse_debug('Game { hand: [Card(0)], outcome: Some(Outcome { winner: One }) }'),
                         {'type': 'Game', 'hand': [{'type': 'Card', 'value': 0}],
                          'outcome': {'type': 'Outcome', 'winner': 'One'}})

    def test_corruption_rejected(self):
        for text in ['Game { x: 1, x: 2 }', 'Game { x: 1', 'Card(1) trailing', '[]!']:
            with self.subTest(text=text), self.assertRaises(ValueError):
                parse_debug(text)

    def test_completion_required(self):
        for text in ['mtg-bench-debug-trace-v1\nstate\tGame { outcome: None }\n',
                     'mtg-bench-debug-trace-v1\nstate\tGame { outcome: None }\ncomplete\n']:
            with self.assertRaises(ValueError):
                read_trace(text)


if __name__ == '__main__':
    unittest.main()
