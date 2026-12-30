import contextlib
import copy
import io
import json
import runpy
import sys
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from mtg_data import bridge as b, catalog as c, experiments as e, snapshots as s
from mtg_data.__main__ import main

ROOT = Path(__file__).resolve().parents[2]
FIXTURE = Path(__file__).parent / 'fixtures/bridge.jsonl'


class Bridge(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.rows = [json.loads(line) for line in FIXTURE.read_text().splitlines()]

    def catalog(self, rows=None):
        path = self.root / 'input.jsonl'
        path.write_text(''.join(json.dumps(r) + '\n' for r in (self.rows if rows is None else rows)))
        return Path(e.fixture_catalog(path, self.root / 'fixture')['directory'])

    def test_catalog_compiles_to_the_reviewed_runtime_artifact(self):
        cat = self.catalog()
        compiler = ROOT / 'scripts/compile-registry'
        with patch.object(sys, 'argv', [str(compiler), '--catalog', str(cat), '--artifact-only', '--check']):
            with self.assertRaises(SystemExit) as result:
                runpy.run_path(str(compiler), run_name='__main__')
            self.assertEqual(result.exception.code, 0)

    def test_exact_export_reproducibility_and_status_separation(self):
        cat = self.catalog()
        first = b.build(cat, ROOT)
        self.assertEqual(first, b.build(cat, ROOT))
        self.assertEqual([x['engine_id'] for x in first['cards']], list(range(60)))
        self.assertEqual(len({x['oracle_id'] for x in first['cards']}), 60)
        bear = b.inspect_card(cat, ROOT, 'Grizzly Bears', True)
        self.assertEqual(bear['implementation_status'], 'supported_two_deck')
        self.assertEqual(bear['proof_status'], 'registered_refinement')
        cub = b.inspect_card(cat, ROOT, 'Bear Cub', True)
        self.assertEqual(cub['implementation_status'], 'supported_registry_fixture')
        self.assertEqual(cub['proof_status'], 'registered_refinement')
        for name in ('Serra Angel', 'Abbey Griffin', 'Canopy Spider', 'Giant Spider',
                     'Mountain', 'Raging Goblin', 'Goblin Chariot', 'Youthful Knight',
                     'Fencing Ace', 'Ridgetop Raptor', 'Stampeding Rhino', 'Sedge Scorpion',
                     'Daybreak Chaplain', 'Brawn', 'Greater Basilisk'):
            added = b.inspect_card(cat, ROOT, name, True)
            self.assertEqual(added['implementation_status'], 'supported_registry_fixture')
            self.assertEqual(added['proof_status'], 'registered_refinement')
        for name in ('Shock', 'Lightning Strike', 'Arc Trail', 'Island', 'Divination',
                     'Concentrate', 'Plummet', 'Vengeance', 'Giant Growth', 'Titanic Growth',
                     'Jump', 'Mighty Leap', 'Llanowar Elves', 'Elvish Mystic',
                     'Prodigal Sorcerer', 'Prodigal Pyromancer', 'Archivist', 'Azure Mage',
                     'Elvish Visionary', 'Feral Prowler', 'Battlegrowth', 'Doomed Traveler',
                     'Dawn Elemental', 'Ironshell Beetle', 'Raise the Alarm', 'Dragon Fodder'):
            internal = b.inspect_card(cat, ROOT, name, True)
            self.assertEqual(internal['implementation_status'], 'supported_internal_fixture')
            self.assertEqual(internal['proof_status'], 'registered_refinement')
        self.assertTrue(any(x['status'] == 'not_legal' for x in bear['standard_legality']))
        self.assertTrue(any(x['rule'] == 'Catalog and decks' and 'Catalog.table' in x['theorems'] for x in first['proof']['rules']))
        self.assertNotIn('image', json.dumps(first).lower())

    def test_unsupported_legal_card_and_cli_rejection(self):
        cat = self.catalog()
        status = b.inspect_card(cat, ROOT, 'Druid of the Cowl')
        self.assertEqual(status['implementation_status'], 'unsupported')
        self.assertEqual(status['proof_status'], 'none')
        self.assertNotIn('engine_id', status)
        self.assertTrue(any(x['status'] == 'legal' for x in status['standard_legality']))
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()) as err:
            self.assertEqual(main(['bridge', str(cat), '--repo', str(ROOT), '--card', 'Druid of the Cowl', '--require-supported']), 1)
            self.assertIn('Unsupported engine import', err.getvalue())
            self.assertEqual(main(['bridge', str(cat), '--repo', str(ROOT), '--card', 'Forest', '--require-supported']), 0)
        with self.assertRaisesRegex(s.SnapshotError, 'No card'):
            b.inspect_card(cat, ROOT, 'Not a real card', True)

    def test_all_gameplay_changes_fail_closed(self):
        changes = {'name': 'Different Bear', 'mana_cost': '{G}', 'type_line': 'Creature — Elf',
                   'power': '3', 'toughness': '3', 'oracle_text': 'Flying', 'colors': ['W'],
                   'color_identity': ['W'], 'keywords': ['Flying'], 'cmc': 1.0,
                   'layout': 'transform', 'oracle_id': 'different-identity'}
        for field, value in changes.items():
            with self.subTest(field=field):
                rows = copy.deepcopy(self.rows)
                rows[1][field] = value
                with self.assertRaisesRegex(s.SnapshotError, 'review required'):
                    b.build(self.catalog(rows), ROOT)

    def test_missing_ambiguous_and_new_revisions_rejected(self):
        duplicate = copy.deepcopy(self.rows[1]); duplicate['id'] = 'another-printing'; duplicate['oracle_id'] = 'another-identity'
        revised = copy.deepcopy(self.rows[1]); revised['id'] = 'revised-printing'; revised['power'] = '3'
        for rows in (self.rows[1:], self.rows + [duplicate], self.rows + [revised]):
            with self.assertRaisesRegex(s.SnapshotError, 'review required'):
                b.build(self.catalog(rows), ROOT)

    def test_printings_legality_and_order_do_not_change_engine_mapping(self):
        cat = self.catalog()
        original = b.build(cat, ROOT)
        rows = copy.deepcopy(self.rows)
        rows.reverse()
        for row in rows:
            row['prices'] = {'usd': '9.99'}
            row['legalities']['standard'] = 'banned'
        extra = copy.deepcopy(rows[0]); extra['id'] = 'extra-printing'; rows.append(extra)
        updated = b.build(self.catalog(rows), ROOT)
        for a, z in zip(original['cards'], updated['cards']):
            self.assertEqual({k:v for k,v in a.items() if k != 'standard_legality'}, {k:v for k,v in z.items() if k != 'standard_legality'})
        self.assertNotEqual(original['manifest_hash'], updated['manifest_hash'])

    def test_runtime_proof_and_registry_changes_invalidate_binding(self):
        original = b.revision_files(ROOT)
        for name in ('crates/engine/src/cards.rs', 'crates/engine/src/lib.rs', 'proofs/Catalog.lean', 'proofs/coverage.json'):
            changed = dict(original); changed[name] = '0' * 64
            with patch.object(b, 'revision_files', return_value=changed):
                with self.assertRaisesRegex(s.SnapshotError, 'revision changed'):
                    b.contract(ROOT)

    def test_fixture_matches_pinned_source_projection_and_no_artwork(self):
        pin, _ = b.contract(ROOT)
        self.assertEqual(len(self.rows), 61)
        self.assertEqual(self.rows, c.scrub(self.rows))
        for entry in pin['cards']:
            row = next(r for r in self.rows if r['oracle_id'] == entry['oracle_id'])
            self.assertEqual(row['name'], entry['gameplay']['name'])


if __name__ == '__main__':
    unittest.main()
