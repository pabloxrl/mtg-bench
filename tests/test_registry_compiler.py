"""Exercise fail-closed catalog/overlay compilation without touching shipped inputs."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


class RegistryCompiler(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        for name in ('scripts/compile-registry', 'data/registry-source.json',
                     'data/registry-reviewed.json', 'crates/engine/src/registry.tsv',
                     'crates/engine/src/registry_data.rs', 'crates/engine/src/decks.tsv'):
            target = self.root / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / name, target)
        self.source = json.loads((self.root / 'data/registry-source.json').read_text())
        self.review = json.loads((self.root / 'data/registry-reviewed.json').read_text())

    def compile(self, *args):
        (self.root / 'data/registry-source.json').write_text(json.dumps(self.source))
        (self.root / 'data/registry-reviewed.json').write_text(json.dumps(self.review))
        return subprocess.run([sys.executable, self.root / 'scripts/compile-registry', *args],
                              capture_output=True, text=True, cwd=ROOT)

    def rejected(self):
        artifact = self.root / 'crates/engine/src/registry.tsv'
        table = artifact.with_name('registry_data.rs')
        decks = artifact.with_name('decks.tsv')
        before = (artifact.read_bytes(), table.read_bytes(), decks.read_bytes())
        result = self.compile()
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertEqual(before, (artifact.read_bytes(), table.read_bytes(), decks.read_bytes()))

    def test_external_definition_reproduces_without_dispatch(self):
        result = self.compile('--check')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.source['cards'][14]['gameplay']['name'], 'Bear Cub')

    def test_keyword_definitions_reject_extra_or_conditional_instructions(self):
        for text in ['Haste\nWhen this creature enters, draw a card.',
                     'This creature has haste as long as you control a Mountain.',
                     'Haste, haste', 'Haste (Pay {R} to activate.)']:
            with self.subTest(text=text):
                game = self.source['cards'][20]['gameplay']
                game['oracle_text'] = text
                revision = hashlib.sha256(json.dumps(game, sort_keys=True,
                    separators=(',', ':'), ensure_ascii=False).encode()).hexdigest()
                self.source['cards'][20]['card_version'] = revision
                self.review['cards'][20]['card_revision'] = revision
                self.rejected()

    def test_graveyard_grant_rejects_changed_condition_or_effect(self):
        original = self.source['cards'][32]['gameplay']['oracle_text']
        for text in [original.replace('Forest', 'Mountain'),
                     original.replace('graveyard', 'hand'),
                     original.replace('have trample', 'have deathtouch'),
                     original + "\nDraw a card.", original + "\n" + original]:
            with self.subTest(text=text):
                game = self.source['cards'][32]['gameplay']
                game['oracle_text'] = text
                revision = hashlib.sha256(json.dumps(game, sort_keys=True,
                    separators=(',', ':'), ensure_ascii=False).encode()).hexdigest()
                self.source['cards'][32]['card_version'] = revision
                self.review['cards'][32]['card_revision'] = revision
                self.rejected()

    def test_basic_land_subtype_cannot_impersonate_forest(self):
        game = self.source['cards'][0]['gameplay']
        game['type_line'] = 'Basic Land — Mountain'
        revision = hashlib.sha256(json.dumps(game, sort_keys=True,
            separators=(',', ':'), ensure_ascii=False).encode()).hexdigest()
        self.source['cards'][0]['card_version'] = revision
        self.review['cards'][0]['card_revision'] = revision
        self.rejected()

    def test_revision_drift_and_missing_records(self):
        self.source['cards'][1]['gameplay']['power'] = '3'
        self.rejected()
        self.source['cards'].pop(1)
        self.rejected()

    def test_duplicate_identity_and_unsupported_operation(self):
        self.review['cards'][1]['oracle_id'] = self.review['cards'][0]['oracle_id']
        self.rejected()
        self.review['cards'][1]['oracle_id'] = self.source['cards'][1]['oracle_id']
        self.review['cards'][1]['operation'] = 'draw:1'
        self.rejected()

    def test_missing_deck_definition_and_hostile_counts(self):
        component = self.review['decks']['fixture'][2]
        original = component.copy()
        for field, value in [('oracle_id', 'unknown'), ('count', 0), ('count', 41), ('count', True)]:
            with self.subTest(field=field, value=value):
                component.update(original)
                component[field] = value
                self.rejected()

    def test_review_cannot_enable_unsupported_cost_or_stats(self):
        for field, value in [('mana_cost', '{X}{G}'), ('mana_cost', '{1}{1}{G}'),
                             ('mana_cost', '{7}{G}'), ('power', '99'),
                             ('toughness', '0'), ('layout', 'transform')]:
            with self.subTest(field=field, value=value):
                original = self.source['cards'][1]['gameplay'].copy()
                game = self.source['cards'][1]['gameplay']
                game[field] = value
                revision = hashlib.sha256(json.dumps(game, sort_keys=True,
                    separators=(',', ':'), ensure_ascii=False).encode()).hexdigest()
                self.source['cards'][1]['card_version'] = revision
                self.review['cards'][1]['card_revision'] = revision
                self.rejected()
                self.source['cards'][1]['gameplay'] = original


    def test_activation_overlay_rejects_extra_rules_and_changed_costs(self):
        for text in ['{T}: Add {G}.\nWhen this creature dies, draw a card.',
                     '{T}, Sacrifice this creature: Add {G}.',
                     '{T}: Add {G}{G}.', '{1}, {T}: Add {G}.']:
            with self.subTest(text=text):
                game = self.source['cards'][46]['gameplay']
                game['oracle_text'] = text
                revision = hashlib.sha256(json.dumps(game, sort_keys=True,
                    separators=(',', ':'), ensure_ascii=False).encode()).hexdigest()
                self.source['cards'][46]['card_version'] = revision
                self.review['cards'][46]['card_revision'] = revision
                self.rejected()

    def test_activation_fixture_is_exactly_forty_cards(self):
        recipe = self.review['decks']['activated_internal']
        self.assertEqual(sum(row['count'] for row in recipe), 40)
        recipe[-1]['count'] += 1
        self.rejected()


if __name__ == '__main__':
    unittest.main()
