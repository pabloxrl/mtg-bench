import contextlib
import copy
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from mtg_data import embeddings as b, experiments as e, snapshots as s
from mtg_data.__main__ import main

FIXTURE = Path(__file__).parent / 'fixtures/catalog.jsonl'


class Embeddings(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.directory = Path(e.fixture_catalog(FIXTURE, self.root)['directory'])
        self.output = self.root / 'vectors'

    def generate(self, **kw):
        return b.generate(self.directory, self.output, **kw)

    def test_cache_resume_change_and_settings(self):
        calls = []
        def encode(texts):
            calls.append(texts)
            if len(calls) == 2:
                raise KeyboardInterrupt
            return [b.unit([1.] + [0.] * 383) for _ in texts]
        with self.assertRaises(KeyboardInterrupt):
            self.generate(kind='text', batch_size=2, encoder=encode)
        self.assertEqual(len(list((self.output / 'cache').glob('*.json'))), 2)
        self.assertFalse(list(self.output.glob('*.json')))
        calls.clear()
        def resume(texts):
            calls.extend(texts)
            return [b.unit([1.] + [0.] * 383) for _ in texts]
        done = self.generate(kind='text', batch_size=2, encoder=resume)
        self.assertEqual((done['generated'], done['reused']), (4, 2))
        self.assertEqual(len(calls), 4)
        calls.clear()
        self.assertEqual(self.generate(kind='text', batch_size=2, encoder=resume)['reused'], 6)
        self.assertEqual(calls, [])
        changed = self.generate(kind='text', batch_size=2, exclude_name=True, encoder=resume)
        self.assertNotEqual(done['artifact_id'], changed['artifact_id'])
        self.assertEqual(changed['generated'], 6)
        changed_settings = self.generate(kind='text', batch_size=3, encoder=resume)
        self.assertEqual(changed_settings['generated'], 6)

    def test_exact_input_invalidation_across_catalog_revision(self):
        self.generate()
        rows = [json.loads(x) for x in FIXTURE.read_text().splitlines()]
        # Change both reprints of one identity, retaining a single new revision.
        for row in rows:
            if row['oracle_id'] == 'o-normal':
                row['power'] = '7'
        changed = self.root / 'changed.jsonl'
        changed.write_text('\n'.join(json.dumps(r) for r in rows))
        other = e.fixture_catalog(changed, self.root / 'other')['directory']
        result = b.generate(other, self.output)
        self.assertEqual((result['generated'], result['reused']), (1, 5))

    def test_mapping_cosine_and_source_filters(self):
        done = self.generate()
        artifact = b.load(done['artifact'], self.directory)
        self.assertEqual(len(artifact['mapping']), 6)
        for vector in artifact['vectors']:
            self.assertAlmostEqual(b.cosine(vector, vector), 1, places=5)
        result = b.neighbors(self.directory, done['artifact'], 'o-normal', 5, True)
        self.assertLessEqual(len(result['rows']), 3)
        self.assertEqual([r['cosine'] for r in result['rows']], sorted((r['cosine'] for r in result['rows']), reverse=True))
        self.assertTrue(all('source_fields' in r and r['runtime_support'] == 'unverified_catalog_mapping' for r in result['rows']))
        self.assertNotIn('image_uris', json.dumps(result))
        mapping = {(r['oracle_id'], r['card_version']): i for i, r in enumerate(artifact['mapping'])}
        query_index = next(i for i, r in enumerate(artifact['mapping']) if r['oracle_id'] == 'o-normal')
        for row in result['rows']:
            index = mapping[(row['oracle_id'], row['card_version'])]
            self.assertNotEqual(index, query_index)
            self.assertAlmostEqual(row['cosine'], b.cosine(artifact['vectors'][query_index], artifact['vectors'][index]))
        with self.assertRaisesRegex(s.SnapshotError, 'Date'):
            b.neighbors(self.directory, done['artifact'], 'o-normal', observed_date='1900-01-01')
        with self.assertRaises(s.SnapshotError):
            b.neighbors(self.directory, done['artifact'], 'missing')

    def test_corruption_and_incompatible_metadata(self):
        done = self.generate()
        path = Path(done['artifact'])
        original = json.loads(path.read_text())
        for modify in (lambda x: x['vectors'][0].pop(),
                       lambda x: x['settings'].update(dimension=2),
                       lambda x: x['mapping'].reverse(),
                       lambda x: x['settings']['model'].update(algorithm='different')):
            value = copy.deepcopy(original)
            modify(value)
            b.atomic_json(path, value)
            with self.assertRaises(s.SnapshotError):
                b.load(path)
        reordered = copy.deepcopy(original)
        reordered['mapping'].reverse()
        reordered['artifact_id'] = s.digest({k: reordered[k] for k in ('catalog', 'settings', 'standard_paper', 'mapping')})
        b.atomic_json(path, reordered)
        with self.assertRaisesRegex(s.SnapshotError, 'identity/order'):
            b.load(path)
        path.unlink()
        cache = next((self.output / 'cache').glob('*.json'))
        entry = json.loads(cache.read_text())
        entry['vector'][0] = 100
        b.atomic_json(cache, entry)
        with self.assertRaisesRegex(s.SnapshotError, 'Corrupt'):
            self.generate()
        for vector in ([0.] * 384, [float('nan')] * 384, [1.]):
            with self.assertRaises(s.SnapshotError):
                b.validate_vector(vector, 384)
        with self.assertRaises(s.SnapshotError):
            b.cosine([1], [1, 2])

    def test_model_metadata_offline_download_cache(self):
        self.assertEqual(len(b.MODEL['revision']), 40)
        self.assertEqual(set(b.MODEL['files']), {'onnx/model.onnx', 'tokenizer.json'})
        self.assertEqual(b.MODEL['dimension'], 384)
        with patch('urllib.request.urlopen', side_effect=AssertionError('network forbidden')):
            with self.assertRaisesRegex(s.SnapshotError, 'model-download'):
                b.LocalModel(self.root)
            self.generate()
        data = b'text model test bytes'
        files = {'tokenizer.json': __import__('hashlib').sha256(data).hexdigest()}
        with patch.dict(b.MODEL, {'files': files}):
            target = self.root / b.MODEL['revision'] / 'tokenizer.json'
            target.parent.mkdir()
            target.write_bytes(data)
            with patch('urllib.request.urlopen', side_effect=AssertionError('network forbidden')):
                self.assertEqual(b.download(self.root)['status'], 'verified-local-cache')
            target.write_bytes(b'changed')
            with self.assertRaises(s.SnapshotError):
                b.model_files(self.root)

    def test_explicit_download_atomic_hash_validation_and_retry(self):
        data = b'local tokenizer bytes'
        digest = __import__('hashlib').sha256(data).hexdigest()
        files = {'tokenizer.json': digest}
        with patch.dict(b.MODEL, {'files': files}):
            target = self.root / b.MODEL['revision'] / 'tokenizer.json'
            with patch('urllib.request.urlopen', side_effect=[OSError('temporary'), io.BytesIO(data)]) as fetch, patch('time.sleep'):
                b.download(self.root)
                self.assertEqual(fetch.call_count, 2)
                self.assertIn(b.MODEL['revision'], fetch.call_args[0][0].full_url)
            self.assertEqual(target.read_bytes(), data)
            target.unlink()
            with patch('urllib.request.urlopen', return_value=io.BytesIO(b'corrupt')):
                with self.assertRaisesRegex(s.SnapshotError, 'hash mismatch'):
                    b.download(self.root)
            self.assertFalse(target.exists())
            self.assertEqual(list(target.parent.iterdir()), [])

    def test_long_input_chunks_preserve_all_ordered_tokens(self):
        tokens = list(range(1000, 1700))
        chunks = list(b.token_chunks(tokens))
        self.assertEqual([len(c) for c in chunks], [256, 256, 194])
        self.assertEqual([t for chunk in chunks for t in chunk[1:-1]], tokens)
        self.assertTrue(all(c[0] == 101 and c[-1] == 102 for c in chunks))
        self.assertEqual(list(b.token_chunks([])), [[101, 102]])

    def test_invalid_batch_and_encoder_shape(self):
        for batch in (0, 257):
            with self.assertRaises(s.SnapshotError):
                self.generate(batch_size=batch)
        with self.assertRaisesRegex(s.SnapshotError, 'row count'):
            self.generate(kind='text', encoder=lambda texts: [])
        with self.assertRaises(s.SnapshotError):
            self.generate(kind='text', encoder=lambda texts: [[1.0] for _ in texts])
        self.assertFalse(list(self.output.glob('*.json')))

    def test_split_comparison_and_cli(self):
        paths = [self.generate(kind=k, encoder=lambda texts: [b.unit([1.] + [0.] * 383) for _ in texts])['artifact'] for k in ('lexical', 'structured', 'text')]
        split = self.root / 'split.json'
        split.write_text(json.dumps(e.splits(self.directory, 42, .5)))
        result = b.compare(self.directory, paths, split)
        self.assertEqual(set(result['results']), {'lexical', 'structured', 'text', 'combined'})
        self.assertGreater(result['train_revisions'], 0)
        self.assertGreater(result['test_revisions'], 0)
        tampered = json.loads(split.read_text())
        tampered['assignments']['o-normal'] = 'invalid'
        split.write_text(json.dumps(tampered))
        with self.assertRaisesRegex(s.SnapshotError, 'Split manifest'):
            b.compare(self.directory, paths, split)
        for args in (['embed', str(self.directory), '--output', str(self.output)],
                     ['similar', str(self.directory), paths[0], '--card', 'o-normal']):
            with contextlib.redirect_stdout(io.StringIO()) as out:
                self.assertEqual(main(args), 0)
                self.assertIsInstance(json.loads(out.getvalue()), dict)


if __name__ == '__main__':
    unittest.main()
