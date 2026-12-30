"""Exercise fail-closed catalog/overlay compilation without touching shipped inputs."""
import hashlib
import json
import os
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

    def check_generated_rust(self):
        # Compile the actual engine and its compile-time loader guard against
        # this temporary compiler output. Do not copy over that output or run
        # the synthetic recipes as claimed supported games.
        for name in ('Cargo.toml', 'Cargo.lock', 'rust-toolchain.toml'):
            shutil.copyfile(ROOT / name, self.root / name)
        shutil.copytree(ROOT / 'crates', self.root / 'crates', dirs_exist_ok=True,
                        ignore=shutil.ignore_patterns('registry.tsv', 'registry_data.rs', 'decks.tsv'))
        result = subprocess.run(
            ['cargo', 'check', '--offline', '--locked', '-p', 'mtg-engine'],
            capture_output=True, text=True, cwd=self.root,
            env={**os.environ, 'CARGO_TARGET_DIR': str(self.root / 'target')})
        self.assertEqual(result.returncode, 0, result.stderr)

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


    def trigger_fixture(self, text, operation, *, name='Compiler Trigger Fixture'):
        # Synthetic source mutations exercise compilation/rejection only; they
        # are not reference-engine or real-card support evidence.
        game = self.source['cards'][1]['gameplay']
        game['name'] = name
        game['oracle_text'] = text
        revision = hashlib.sha256(json.dumps(game, sort_keys=True,
            separators=(',', ':'), ensure_ascii=False).encode()).hexdigest()
        self.source['cards'][1]['card_version'] = revision
        self.review['cards'][1]['card_revision'] = revision
        self.review['cards'][1]['operation'] = operation

    def test_self_trigger_templates_emit_typed_data_without_name_dispatch(self):
        for name in ['Compiler Trigger Fixture', 'Another Source Name']:
            for source in ['this creature', name]:
                for event, operation, variant in [
                    ('enters', 'enter', 'EntersBattlefield'),
                    ('enters the battlefield', 'enter', 'EntersBattlefield'),
                    ('dies', 'dies', 'Dies'),
                ]:
                    with self.subTest(name=name, source=source, event=event):
                        self.trigger_fixture(f'When {source} {event}, draw a card.',
                                             f'trigger:{operation}:draw:1', name=name)
                        result = self.compile()
                        self.assertEqual(result.returncode, 0, result.stderr)
                        table = (self.root / 'crates/engine/src/registry_data.rs').read_text()
                        definition = table.split('pub const DEFINITION_1:', 1)[1].split(
                            'pub const DEFINITION_2:', 1)[0]
                        self.assertIn('Ability::Triggered(crate::triggers::Ability', definition)
                        self.assertIn('event: crate::triggers::EventKind::'+variant, definition)
                        self.assertIn('TargetChoices::None', definition)
                        self.assertIn('PlayerBinding::Controller', definition)
                        self.assertIn('Quantity::Fixed(1)', definition)
                        self.assertIn('second: None', definition)
                        self.assertEqual(self.compile('--check').returncode, 0)
        self.check_generated_rust()

    def test_trigger_overlay_rejects_mismatches_and_unimplemented_templates(self):
        cases = [
            ('When this creature dies, draw a card.', 'trigger:enter:draw:1'),
            ('When this creature enters, draw a card.', 'trigger:enter:draw:2'),
            ('When this creature enters, you may draw a card.', 'trigger:enter:draw:1'),
            ('Whenever another creature dies, draw a card.', 'trigger:dies:draw:1'),
            ('When Unrelated Name enters, draw a card.', 'trigger:enter:draw:1'),
            ('When this creature dies, draw two cards.', 'trigger:dies:draw:1'),
            ('When this creature enters, draw a card.\nWhen this creature dies, draw a card.',
             'trigger:enter:draw:1'),
            ('When this creature enters, draw a card. Then discard a card.', 'trigger:enter:draw:1'),
            ('When this creature enters, draw a card.\nFlying', 'trigger:enter:draw:1'),
        ]
        for text, operation in cases:
            with self.subTest(text=text, operation=operation):
                self.trigger_fixture(text, operation)
                self.rejected()

    def test_counter_instruction_is_shared_by_spell_and_self_trigger_data(self):
        original = self.source['cards'][1]['gameplay'].copy()
        for kind, text, operation, variant in [
            ('Creature — Insect', 'When this creature enters, put a +1/+1 counter on target creature.',
             'trigger:enter:counters:1', 'Ability::Triggered'),
            ('Instant', 'Put a +1/+1 counter on target creature.', 'counters:1', 'Ability::Spell'),
        ]:
            with self.subTest(kind=kind):
                self.source['cards'][1]['gameplay'] = original.copy()
                game = self.source['cards'][1]['gameplay']
                game['type_line'] = kind
                if kind == 'Instant':
                    game['power'] = game['toughness'] = None
                self.trigger_fixture(text, operation)
                result = self.compile()
                self.assertEqual(result.returncode, 0, result.stderr)
                table = (self.root / 'crates/engine/src/registry_data.rs').read_text()
                definition = table.split('pub const DEFINITION_1:', 1)[1].split('pub const DEFINITION_2:', 1)[0]
                self.assertIn(variant, definition)
                self.assertIn('Instruction::AddCounters', definition)
                self.assertIn('TargetFilter::Creature', definition)
                self.assertIn('TargetSlot::First', definition)
                self.assertIn('Quantity::Fixed(1)', definition)
                self.assertEqual(self.compile('--check').returncode, 0)
                self.check_generated_rust()
        self.source['cards'][1]['gameplay'] = original.copy()
        for text, operation in [
            ('When this creature enters, put two +1/+1 counters on target creature.', 'trigger:enter:counters:1'),
            ('When this creature enters, put a +1/+1 counter on up to one target creature.', 'trigger:enter:counters:1'),
            ('When this creature enters, put a +1/+1 counter on target creature.', 'trigger:enter:draw:1'),
        ]:
            with self.subTest(text=text):
                self.trigger_fixture(text, operation)
                self.rejected()

    def test_trigger_overlay_cannot_hide_intrinsic_keywords(self):
        self.trigger_fixture('When this creature enters, draw a card.', 'trigger:enter:draw:1')
        self.source['cards'][1]['gameplay']['keywords'] = ['Flying']
        self.trigger_fixture('When this creature enters, draw a card.', 'trigger:enter:draw:1')
        self.rejected()

    def test_self_prevention_compiles_and_rejects_other_replacements(self):
        index = next(i for i, record in enumerate(self.source['cards'])
                     if record['gameplay']['name'] == 'Dawn Elemental')
        result = self.compile('--check')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.check_generated_rust()
        original = self.source['cards'][index]['gameplay']['oracle_text']
        for text in [original.replace('all damage', 'the next 1 damage'),
                     original.replace('this creature', 'you'),
                     original.replace('all damage', 'all combat damage'),
                     original + '\nDraw a card.', original + '\n' + original,
                     original + '\nAs long as this card is in your graveyard and you control a Forest, creatures you control have trample.']:
            with self.subTest(text=text):
                game = self.source['cards'][index]['gameplay']
                game['oracle_text'] = text
                revision = hashlib.sha256(json.dumps(game, sort_keys=True,
                    separators=(',', ':'), ensure_ascii=False).encode()).hexdigest()
                self.source['cards'][index]['card_version'] = revision
                self.review['cards'][index]['card_revision'] = revision
                self.rejected()

    def test_typed_tokens_compile_without_inheriting_creator_keywords(self):
        result = self.compile('--check')
        self.assertEqual(result.returncode, 0, result.stderr)
        self.check_generated_rust()
        for name, changes in [
            ('Doomed Traveler', [
                ('this creature dies', 'another creature dies'),
                ('create a 1/1', 'create two 1/1'),
                ('Spirit', 'Angel'),
                ('with flying.', 'with flying and vigilance.'),
                ('When', 'Whenever'),
            ]),
            ('Raise the Alarm', [('two', 'three'), ('white', 'green'), ('Soldier', 'Spirit')]),
            ('Dragon Fodder', [('red', 'white'), ('1/1', '2/2')]),
        ]:
            index = next(i for i, record in enumerate(self.source['cards'])
                         if record['gameplay']['name'] == name)
            original = self.source['cards'][index]['gameplay'].copy()
            for old, new in changes:
                with self.subTest(name=name, old=old, new=new):
                    game = original.copy()
                    game['oracle_text'] = game['oracle_text'].replace(old, new)
                    self.source['cards'][index]['gameplay'] = game
                    revision = hashlib.sha256(json.dumps(game, sort_keys=True,
                        separators=(',', ':'), ensure_ascii=False).encode()).hexdigest()
                    self.source['cards'][index]['card_version'] = revision
                    self.review['cards'][index]['card_revision'] = revision
                    self.rejected()
            self.source['cards'][index]['gameplay'] = original
            revision = hashlib.sha256(json.dumps(original, sort_keys=True,
                separators=(',', ':'), ensure_ascii=False).encode()).hexdigest()
            self.source['cards'][index]['card_version'] = revision
            self.review['cards'][index]['card_revision'] = revision


if __name__ == '__main__':
    unittest.main()
