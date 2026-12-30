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

    def spell_fixture(self, recipe_name="spells_internal"):

        import json
        from references.scenario import REVIEW, SOURCE
        reviewed = json.loads(REVIEW.read_text())
        names = {r['oracle_id']: r['gameplay']['name']
                 for r in json.loads(SOURCE.read_text())['cards']}
        recipe = reviewed['decks'][recipe_name]
        pile = [names[r['oracle_id']] for r in recipe for _ in range(r['count'])]
        for player in range(2):
            for cid, name in zip(self.scenario['libraries'][player], pile):
                self.scenario['cards'][cid] = name
        self.scenario['version'] = 2
        return {name: cid for cid, name in self.scenario['cards'].items() if cid.startswith('p0')}

    def test_spell_fixture_requires_priority_protocol(self):
        self.spell_fixture()
        validate(self.scenario)
        self.scenario['version'] = 1
        with self.assertRaisesRegex(ValueError, 'Unsupported deck'):
            validate(self.scenario)

    def test_temporary_and_destroy_spells_require_creature_targets(self):
        ids = self.spell_fixture()
        for name in ('Plummet', 'Vengeance', 'Giant Growth', 'Titanic Growth', 'Jump', 'Mighty Leap'):
            self.scenario['actions'] = [dict(kind='CastTargeted', player=0,
                card=ids[name], payment=[0]*6, targets=[dict(card=ids['Grizzly Bears'])])]
            validate(self.scenario)
            self.scenario['actions'][0]['targets'] = [dict(player=1)]
            with self.assertRaisesRegex(ValueError, 'creature target'):
                validate(self.scenario)

    def test_draw_spells_have_no_announced_target(self):
        ids = self.spell_fixture()
        for name in ('Divination', 'Concentrate'):
            self.scenario['actions'] = [dict(kind='CastPaid', player=0,
                card=ids[name], payment=[0]*6, targets=[])]
            validate(self.scenario)
            self.scenario['actions'][0]['targets'] = [dict(player=0)]
            with self.assertRaisesRegex(ValueError, 'Target arity'):
                validate(self.scenario)

    def test_activated_fixture_version_and_targets(self):
        ids = self.spell_fixture('activated_internal')
        with self.assertRaisesRegex(ValueError, 'Unsupported deck'):
            validate(self.scenario)
        self.scenario['version'] = 3
        for name in ('Llanowar Elves', 'Elvish Mystic', 'Archivist', 'Azure Mage'):
            self.scenario['actions'] = [dict(kind='Activate', player=0,
                card=ids[name], payment=[0]*6, targets=[])]
            validate(self.scenario)
            self.scenario['actions'][0]['targets'] = [dict(player=1)]
            with self.assertRaisesRegex(ValueError, 'Target arity'):
                validate(self.scenario)
        for name in ('Prodigal Sorcerer', 'Prodigal Pyromancer'):
            self.scenario['actions'] = [dict(kind='Activate', player=0,
                card=ids[name], payment=[0]*6, targets=[dict(player=1)])]
            validate(self.scenario)
            self.scenario['actions'][0]['targets'] = []
            with self.assertRaisesRegex(ValueError, 'Target arity'):
                validate(self.scenario)
        self.scenario['actions'] = [dict(kind='Activate', player=0,
            card=ids['Forest'], payment=[0]*6, targets=[])]
        with self.assertRaisesRegex(ValueError, 'no reviewed activated ability'):
            validate(self.scenario)

    def test_new_effect_fixtures_require_implemented_reference_protocol(self):
        for recipe in ('triggered_internal', 'effects_internal'):
            self.spell_fixture(recipe)
            for version in (1, 2, 3):
                self.scenario['version'] = version
                with self.assertRaisesRegex(ValueError, 'Unsupported deck'):
                    validate(self.scenario)
