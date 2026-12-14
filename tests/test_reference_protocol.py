from copy import deepcopy
import unittest
from references.protocol import validate
from references.scenario import NAMES


class ProtocolTests(unittest.TestCase):
    def setUp(self):
        cards, libraries = {}, []
        for player, base in enumerate((0, 7)):
            names = [NAMES[base]] * 16 + [name for name in NAMES[base+1:base+7] for _ in range(4)]
            pile = []
            for i, name in enumerate(names):
                cid = f'p{player}c{i:02}'
                pile.append(cid)
                cards[cid] = name
            libraries.append(pile)
        self.scenario = dict(version=1, initial_player=0, life=[20, 20], cards=cards, libraries=libraries, actions=[])

    def test_existing_decks(self):
        validate(self.scenario)

    def test_duplicate_or_unknown_copy(self):
        for replacement in ('p0c01', 'unknown'):
            candidate = deepcopy(self.scenario)
            candidate['libraries'][0][0] = replacement
            with self.assertRaises(ValueError):
                validate(candidate)

    def test_research_card_is_not_playable(self):
        self.scenario['cards']['p0c16'] = 'Black Lotus'
        with self.assertRaises(ValueError):
            validate(self.scenario)

    def test_duplicate_payment_and_incomplete_shuffle(self):
        for action in [dict(kind='Cast', player=0, card='p0c16', payment=['p0c00', 'p0c00']),
                       dict(kind='Mulligan', player=0, shuffles={'0': ['p0c00']}),
                       dict(kind='PlayLand', player=0, card='p1c00')]:
            self.scenario['actions'] = [action]
            with self.assertRaises(ValueError):
                validate(self.scenario)

    def test_unsupported_constructor_parameters(self):
        self.scenario['life'] = [19, 20]
        with self.assertRaises(ValueError):
            validate(self.scenario)
