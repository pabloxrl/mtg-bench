"""Run the text-only research walkthrough with real, predownloaded local weights."""
import argparse
import json
from pathlib import Path
import platform
import time

from mtg_data import bridge as b, catalog as c, embeddings as v, experiments as e, snapshots as s


def run(args):
    start = time.perf_counter()
    args.output.mkdir(parents=True, exist_ok=True)
    timings = {}
    def timed(name, fn):
        begin = time.perf_counter()
        result = fn()
        timings[name] = round(time.perf_counter() - begin, 3)
        print(name, timings[name], flush=True)
        return result
    if args.fixture:
        built = timed('fixture_import_normalize', lambda: e.fixture_catalog(args.fixture, args.output / 'fixture'))
        catalog = Path(built['directory'])
        source_store = args.output / 'fixture/sources'
        snapshot = built['source']['snapshot_id']
    else:
        source_store, snapshot = args.source_store, args.snapshot
        if source_store is None or snapshot is None:
            raise s.SnapshotError('Choose --fixture or both --source-store and --snapshot')
        built = timed('archived_source_normalize', lambda: c.normalize(source_store, snapshot, args.output / 'catalogs'))
        catalog = args.output / 'catalogs' / built['catalog_id']
    source = timed('snapshot_inspect', lambda: s.inspect(source_store, snapshot))
    meta = timed('catalog_inspect', lambda: e.provenance(catalog))
    standard = timed('standard_query', lambda: e.query(catalog, 'standard'))
    features = timed('features', lambda: e.features(catalog))
    v.atomic_json(args.output / 'features.json', features)
    bridge = timed('bridge_export', lambda: b.build(catalog, args.repo))
    v.atomic_json(args.output / 'bridge.json', bridge)
    supported = timed('supported_card', lambda: b.inspect_card(catalog, args.repo, 'Grizzly Bears', True))
    unsupported = timed('unsupported_card', lambda: b.inspect_card(catalog, args.repo, 'Druid of the Cowl'))
    try:
        b.inspect_card(catalog, args.repo, 'Druid of the Cowl', True)
    except s.SnapshotError as error:
        rejection = str(error)
        if 'Unsupported engine import' not in rejection:
            raise
    else:
        raise AssertionError('Unsupported import unexpectedly accepted')
    observed = meta['observed_at'][:10]
    vectors = timed('actual_local_text_vectors', lambda: v.generate(catalog, args.output / 'vectors', 'text', args.model_cache,
                   batch_size=16, threads=2, standard=True, observed_date=observed))
    neighbors = timed('neighbors', lambda: v.neighbors(catalog, vectors['artifact'], 'Druid of the Cowl', 5, True, observed))
    cached = timed('vector_cache_rerun', lambda: v.generate(catalog, args.output / 'vectors', 'text', args.model_cache,
                  batch_size=16, threads=2, standard=True, observed_date=observed))
    assert cached['artifact_id'] == vectors['artifact_id'] and cached['generated'] == 0
    receipt = {'kind': 'end-to-end-research-walkthrough', 'fixture': bool(args.fixture), 'executed_at': s.now(),
               'source': source, 'catalog': meta, 'standard_pool': {'platform': 'paper', 'observed_date': observed, 'rows': len(standard['rows'])},
               'features': {'artifact_hash': features['artifact_hash'], 'rows': len(features['cards'])},
               'bridge': {'manifest_hash': bridge['manifest_hash'], 'runtime_proof_revision': bridge['runtime_proof_revision'],
                          'pin_hash': bridge['pin_hash'], 'cards': bridge['cards']},
               'supported_example': supported, 'unsupported_example': unsupported, 'import_rejection': rejection,
               'model': v.MODEL, 'model_runtime': v.RUNTIME,
               'vectors': {k:val for k,val in vectors.items() if k != 'artifact'},
               'cache_rerun': {k:val for k,val in cached.items() if k != 'artifact'},
               'neighbors': neighbors, 'timings_seconds': timings, 'total_seconds': round(time.perf_counter()-start,3),
               'conditions': {'python': platform.python_version(), 'host': platform.platform(), 'duckdb': c.duckdb.__version__,
                              'batch_size': 16, 'threads': 2, 'names': 'included',
                              'measurement': 'Single local CPU run; warm model/OS caches possible; verification may overlap; not a throughput guarantee'},
               'limits': 'Text and structured data only. Standard research, not full Standard gameplay or policy training. Bridge references existing proofs; fresh candidate verification/review receipts are separate.'}
    v.atomic_json(args.receipt, receipt)
    print(json.dumps({'catalog': str(catalog), 'receipt': str(args.receipt), 'elapsed_seconds': receipt['total_seconds']}))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fixture', type=Path)
    parser.add_argument('--source-store', type=Path)
    parser.add_argument('--snapshot')
    parser.add_argument('--repo', type=Path, default=Path.cwd())
    parser.add_argument('--model-cache', type=Path, default=Path('.artifacts/models'))
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--receipt', type=Path, required=True)
    run(parser.parse_args())


if __name__ == '__main__':
    main()
