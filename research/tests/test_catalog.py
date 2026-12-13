import copy
import gzip
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from mtg_data import catalog as c, snapshots as s
from mtg_data.__main__ import main

FIXTURE = Path(__file__).parent / "fixtures/catalog.jsonl"


class LocalClient:
    def __init__(self, data):
        self.data = data

    def fetch(self, url, target, limit):
        target.write_bytes(self.data)
        return {"bytes": len(self.data), "attempts": 1}


class Catalog(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.rows = [json.loads(line) for line in FIXTURE.read_text().splitlines()]

    def snapshot(self, rows=None, date="2026-01-01T00:00:00+00:00"):
        data = gzip.compress(b"\n".join(s.canonical(r) for r in (self.rows if rows is None else rows)), mtime=0)
        source = {"type": "default_cards", "id": "fixture", "updated_at": date,
                  "compressed_size": len(data), "jsonl_download_uri": "https://data.scryfall.io/default-cards/fixture.jsonl.gz"}
        with patch.object(s, "now", return_value=date):
            return s.import_source(self.root, source, LocalClient(data))["snapshot_id"]

    def build(self, rows=None):
        snapshot = self.snapshot(rows)
        manifest = c.normalize(self.root, snapshot, self.root / "catalogs")
        path = self.root / "catalogs" / manifest["catalog_id"]
        return snapshot, manifest, path

    def query(self, path, sql):
        with c.connect() as db:
            c.attach(db, path)
            c.standard_view(db)
            return db.execute(sql).fetchall()

    def test_roundtrip_schema_relations_and_text(self):
        snapshot, manifest, path = self.build()
        self.assertEqual(c.inspect_catalog(path), manifest)
        self.assertEqual(manifest["tables"]["printings"]["rows"], 7)
        self.assertEqual(manifest["tables"]["cards"]["rows"], 6)
        self.assertEqual(manifest["tables"]["quarantine"]["rows"], 0)
        self.assertEqual(self.query(path, "select mana_cost,power,power_numeric,toughness from faces where oracle_id='o-variable'"), [("{X}{W/U}{B/P}", "*", None, "1+*")])
        self.assertEqual(self.query(path, "select name from faces where oracle_id='o-modal' order by face_index"), [("Front",), ("Back",)])
        self.assertEqual(self.query(path, "select colors,color_identity from cards where oracle_id='o-normal'"), [([], ["G"])])
        raw = json.loads(self.query(path, "select raw_json from printings where printing_id='absent'")[0][0])
        self.assertNotIn("mana_cost", raw)
        self.assertIsNone(raw["oracle_text"])
        self.assertEqual(raw["future_unknown"], {"nested": [None, "", []]})
        for table in ("cards", "faces", "printings"):
            for row in self.query(path, f"select * from {table}"):
                self.assertNotIn("never-fetch", str(row))
                self.assertNotIn("image_uris", str(row))
                self.assertNotIn("illustration_id", str(row))
                self.assertNotIn("card_back_id", str(row))
                self.assertNotIn("excluded-card-back-design", str(row))
        self.assertEqual(c.normalize(self.root, snapshot, self.root / "catalogs"), manifest)
        second = c.normalize(self.root, snapshot, self.root / "repeated")
        self.assertEqual({k:v['logical_sha256'] for k,v in manifest['tables'].items()},
                         {k:v['logical_sha256'] for k,v in second['tables'].items()})

    def test_two_snapshots_status_and_platform_history(self):
        _, old, path = self.build()
        old_bytes = (path / "legalities.parquet").read_bytes()
        changed = copy.deepcopy(self.rows)
        changed[0]["legalities"]["standard"] = "banned"
        new_id = self.snapshot(changed, "2026-02-01T00:00:00+00:00")
        new = c.normalize(self.root, new_id, self.root / "catalogs")
        new_path = self.root / "catalogs" / new["catalog_id"]
        self.assertEqual(self.query(path, "select status,observed_at,platform from standard_legality where printing_id='normal' order by platform"),
                         [("legal", "2026-01-01T00:00:00+00:00", "arena_format_unspecified"), ("legal", "2026-01-01T00:00:00+00:00", "paper")])
        self.assertEqual(self.query(new_path, "select status from standard_legality where printing_id='normal' and platform='paper'"), [("banned",)])
        self.assertEqual((path / "legalities.parquet").read_bytes(), old_bytes)
        self.assertEqual(self.query(path, "select status,raw_status from legalities where printing_id='absent' and format='standard'"), [("unknown", None)])
        self.assertEqual(self.query(path, "select status,raw_status from legalities where printing_id='variable' and format='future_format'"), [("unknown", "pending_review")])

    def test_gameplay_hash_is_not_printing_or_legality(self):
        _, _, path = self.build()
        self.assertEqual(self.query(path, "select count(distinct card_version) from printings where oracle_id='o-normal'"), [(1,)])
        changed = copy.deepcopy(self.rows)
        changed[1]["oracle_text"] = "Changed rules"
        _, _, other = self.build(changed)
        self.assertEqual(self.query(other, "select count(distinct card_version) from printings where oracle_id='o-normal'"), [(2,)])

    def test_invalid_quarantined_reconciled_without_losing_source(self):
        rows = copy.deepcopy(self.rows)
        for field, value in (("oracle_id", None), ("power", 2), ("colors", "G"), ("card_faces", []), ("legalities", [])):
            bad = copy.deepcopy(rows[0]); bad[field] = value; rows.append(bad)
        rows.append(rows[0])
        snapshot, manifest, path = self.build(rows)
        self.assertEqual(manifest["status"], "complete_with_quarantine")
        self.assertEqual(manifest["tables"]["quarantine"]["rows"], 6)
        self.assertEqual(manifest["input_records"], 13)
        self.assertEqual(s.inspect(self.root, snapshot)["record_count"], 13)
        with patch('sys.stdout'):
            self.assertEqual(main(["--store", str(self.root), "normalize", snapshot, "--output", str(self.root / "catalogs")]), 2)
        self.assertEqual(len(self.query(path, "select source_hash from quarantine")), 6)

    def test_empty_valid_tables_and_corruption(self):
        bad = copy.deepcopy(self.rows[0]); del bad['oracle_id']
        _, manifest, path = self.build([bad])
        self.assertEqual(manifest['tables']['cards']['rows'], 0)
        self.assertEqual(self.query(path, 'select * from standard_legality'), [])
        with (path / 'printings.parquet').open('ab') as out:
            out.write(b'corrupt')
        with self.assertRaises((s.SnapshotError, c.duckdb.Error)):
            c.inspect_catalog(path)

    def test_cli_and_atomic_failure(self):
        snapshot = self.snapshot()
        with patch.object(Path, 'rename', side_effect=OSError('interrupted')):
            with self.assertRaises(OSError):
                c.normalize(self.root, snapshot, self.root / 'catalogs')
        self.assertEqual(list((self.root / 'catalogs').iterdir()), [])
        with patch('sys.stdout') as stdout:
            self.assertEqual(main(['--store', str(self.root), 'normalize', snapshot, '--output', str(self.root / 'catalogs')]), 0)
            self.assertTrue(stdout.write.called)
        directory = next((self.root / 'catalogs').iterdir())
        with patch('sys.stdout'):
            self.assertEqual(main(['catalog-inspect', str(directory)]), 0)
            self.assertEqual(main(['standard', str(directory), '--platform', 'paper']), 0)

    def test_relational_validator_rejects_bad_keys_orphans_and_order(self):
        _, _, path = self.build()
        for sql in ('insert into cards select * from cards limit 1',
                    "update faces set oracle_id='orphan'",
                    'update faces set face_index=face_index+1',
                    "update legalities set printing_id='orphan'"):
            with c.connect() as db:
                for table in c.SCHEMAS:
                    db.execute(f'create table {table} as select * from read_parquet(?)', [str(path / (table+'.parquet'))])
                db.execute(sql)
                with self.assertRaises(s.SnapshotError):
                    c.check_relations(db)

    def test_source_corruption_does_not_publish(self):
        snapshot = self.snapshot()
        (self.root / 'snapshots' / snapshot / 'source.jsonl.gz').write_bytes(b'broken')
        with self.assertRaises(s.SnapshotError):
            c.normalize(self.root, snapshot, self.root / 'catalogs')
        self.assertFalse((self.root / 'catalogs').exists())

    def test_same_name_and_face_ids_never_become_card_identity(self):
        rows = copy.deepcopy(self.rows)
        rows[-1]['name'] = rows[0]['name']
        missing = copy.deepcopy(rows[2])
        del missing['oracle_id']
        missing['card_faces'][0]['oracle_id'] = 'face-only-oracle'
        rows.append(missing)
        _, manifest, path = self.build(rows)
        self.assertEqual(self.query(path, "select count(*) from cards where name='Normal'"), [(6,)])
        self.assertEqual(manifest['tables']['quarantine']['rows'], 1)

    def test_raw_presence_and_face_unknown_fields(self):
        rows = copy.deepcopy(self.rows)
        rows[2]['card_faces'][1]['future_face_field'] = {'values': [None, '', []]}
        rows[-1]['card_faces'] = None
        rows[-1]['colors'] = None
        _, _, path = self.build(rows)
        raw = json.loads(self.query(path, "select raw_json from printings where printing_id='split'")[0][0])
        self.assertEqual(raw['card_faces'][1]['future_face_field'], {'values': [None, '', []]})
        absent = json.loads(self.query(path, "select gameplay_json from cards where oracle_id='o-absent'")[0][0])
        self.assertIsNone(absent['card_faces'])
        self.assertIsNone(absent['colors'])
        self.assertNotIn('mana_cost', absent)

    def test_concurrent_publication_and_reuse_validate_existing(self):
        snapshot = self.snapshot()
        rename = Path.rename
        winner = []
        def race(stage, destination):
            with patch.object(Path, 'rename', rename):
                winner.append(c.normalize(self.root, snapshot, self.root / 'catalogs'))
            return rename(stage, destination)
        with patch.object(Path, 'rename', race):
            result = c.normalize(self.root, snapshot, self.root / 'catalogs')
        self.assertEqual(result, winner[0])
        directory = self.root / 'catalogs' / result['catalog_id']
        manifest = json.loads((directory / 'manifest.json').read_text())
        manifest['catalog_id'] = 'corrupt'
        (directory / 'manifest.json').write_text(json.dumps(manifest))
        with self.assertRaises(s.SnapshotError):
            c.normalize(self.root, snapshot, self.root / 'catalogs')

    def test_cli_malformed_catalog_has_helpful_error(self):
        _, _, path = self.build()
        (path / 'faces.parquet').write_bytes(b'not parquet')
        with patch('sys.stderr') as err:
            self.assertEqual(main(['catalog-inspect', str(path)]), 1)
            self.assertIn('mtg-data:', str(err.write.call_args_list))


if __name__ == '__main__':
    unittest.main()
