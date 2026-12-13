"""Run with python -m mtg_data (PYTHONPATH=research in the checkout)."""
import argparse
import json
from pathlib import Path
import sys

import duckdb

from .snapshots import Client, SnapshotError, discover, import_source, inspect, source_id


def main(argv=None):
    parser = argparse.ArgumentParser(description="Text-only, immutable Scryfall research snapshots")
    parser.add_argument("--store", type=Path, default=Path(".artifacts/scryfall"))
    sub = parser.add_subparsers(dest="command", required=True)
    listing = sub.add_parser("list", help="Discover current bulk sources; save a selection file")
    listing.add_argument("--output", type=Path, required=True)
    importing = sub.add_parser("import", help="Import an explicit source from a saved list")
    importing.add_argument("--selection-file", type=Path, required=True)
    importing.add_argument("--selection-id", required=True)
    importing.add_argument("--force", action="store_true", help="Fetch again with a new provenance ID")
    inspecting = sub.add_parser("inspect", help="Offline manifest, hash and record-count verification")
    inspecting.add_argument("snapshot_id")
    normalizing = sub.add_parser("normalize", help="Offline text-only Parquet catalog from one immutable snapshot")
    normalizing.add_argument("snapshot_id")
    normalizing.add_argument("--output", type=Path, default=Path(".artifacts/catalogs"))
    catalog = sub.add_parser("catalog-inspect", help="Check catalog hashes, schemas and relations")
    catalog.add_argument("directory", type=Path)
    standard = sub.add_parser("standard", help="Dated provider-reported Standard observations (all statuses)")
    standard.add_argument("directory", type=Path)
    standard.add_argument("--platform", choices=["paper", "mtgo", "arena_format_unspecified", "unspecified"])
    from . import experiments as e
    query = sub.add_parser("query", help="Offline DuckDB card, face, Standard, distribution and revision queries")
    query.add_argument("directory", type=Path)
    query.add_argument("kind", choices=["card", "faces", "standard", "distributions", "compare"])
    query.add_argument("--card", help="Exact name or Oracle ID; returns all matching revisions")
    query.add_argument("--platform", choices=e.PLATFORMS, default="paper")
    query.add_argument("--other", type=Path, help="Second archived catalog for revision-set comparison")
    feature = sub.add_parser("features", help="Versioned structured masks, symbolic stats and full-card text (JSON)")
    feature.add_argument("directory", type=Path)
    feature.add_argument("--exclude-name", action="store_true", help="Omit names and redact exact self/face names in rules text")
    split = sub.add_parser("split", help="Seeded gameplay-identity train/test manifest; all revisions and printings stay together")
    split.add_argument("directory", type=Path)
    split.add_argument("--seed", type=int, required=True)
    split.add_argument("--test-fraction", type=float, default=0.2)
    walk = sub.add_parser("walkthrough", help="Run all examples with deterministic samples from any archived catalog")
    walk.add_argument("directory", type=Path)
    walk.add_argument("--platform", choices=e.PLATFORMS, default="paper")
    walk.add_argument("--other", type=Path, help="Defaults to a self-comparison sanity check")
    fixture = sub.add_parser("fixture", help="Build an offline catalog from a local JSONL fixture; never connects to network")
    fixture.add_argument("input", type=Path)
    fixture.add_argument("--output", type=Path, required=True)
    from . import embeddings as emb
    download = sub.add_parser("model-download", help="Explicitly download and hash-check pinned local text weights/tokenizer")
    download.add_argument("--model-cache", type=Path, default=Path(".artifacts/models"))
    embed = sub.add_parser("embed", help="Offline vectors with exact-input resumable cache")
    embed.add_argument("directory", type=Path)
    embed.add_argument("--output", type=Path, default=Path(".artifacts/vectors"))
    embed.add_argument("--kind", choices=["lexical", "structured", "text"], default="lexical")
    embed.add_argument("--model-cache", type=Path, default=Path(".artifacts/models"))
    embed.add_argument("--batch-size", type=int, default=16)
    embed.add_argument("--threads", type=int, default=2)
    embed.add_argument("--standard", action="store_true", help="Archived paper Standard legal cohort")
    embed.add_argument("--observed-date", help="Exact archived observation YYYY-MM-DD")
    embed.add_argument("--exclude-name", action="store_true")
    similar = sub.add_parser("similar", help="Exact cosine neighbors with source text and runtime status")
    similar.add_argument("directory", type=Path)
    similar.add_argument("artifact", type=Path)
    similar.add_argument("--card", required=True)
    similar.add_argument("--count", type=int, default=10)
    similar.add_argument("--standard", action="store_true")
    similar.add_argument("--observed-date")
    compare = sub.add_parser("embedding-compare", help="Held-out identity-split baseline retrieval diagnostic")
    compare.add_argument("directory", type=Path)
    compare.add_argument("artifacts", nargs=3, type=Path)
    compare.add_argument("--split", type=Path, required=True)
    compare.add_argument("--limit", type=int, default=128)
    bridge = sub.add_parser("bridge", help="Validate/export exactly the supported two-deck identities and proof references")
    bridge.add_argument("directory", type=Path)
    bridge.add_argument("--repo", type=Path, default=Path.cwd(), help="Repository whose runtime/proof content must match reviewed pins")
    bridge.add_argument("--card", help="Inspect separate legality, implementation and proof statuses")
    bridge.add_argument("--require-supported", action="store_true", help="Reject unsupported engine imports; requires --card")
    args = parser.parse_args(argv)
    try:
        if args.command == "bridge":
            from . import bridge as b
            if args.require_supported and not args.card:
                raise SnapshotError("--require-supported requires --card")
            result = b.inspect_card(args.directory, args.repo, args.card, args.require_supported) if args.card else b.build(args.directory, args.repo)
        elif args.command == "model-download":
            result = emb.download(args.model_cache)
        elif args.command == "embed":
            result = emb.generate(args.directory, args.output, args.kind, args.model_cache,
                                  args.batch_size, args.threads, args.standard, args.observed_date, args.exclude_name)
        elif args.command == "similar":
            result = emb.neighbors(args.directory, args.artifact, args.card, args.count, args.standard, args.observed_date)
        elif args.command == "embedding-compare":
            result = emb.compare(args.directory, args.artifacts, args.split, args.limit)
        elif args.command == "query":
            result = e.query(args.directory, args.kind, args.card, args.platform, args.other)
        elif args.command == "features":
            result = e.features(args.directory, args.exclude_name)
        elif args.command == "split":
            result = e.splits(args.directory, args.seed, args.test_fraction)
        elif args.command == "walkthrough":
            result = e.walkthrough(args.directory, args.platform, args.other)
        elif args.command == "fixture":
            result = e.fixture_catalog(args.input, args.output)
            print(json.dumps(result, indent=2))
            return 2 if result["status"] == "complete_with_quarantine" else 0
        elif args.command == "list":
            result = discover(Client())
            with args.output.open("x") as out:
                json.dump(result, out, indent=2)
                out.write("\n")
        elif args.command == "import":
            listing = json.loads(args.selection_file.read_text())
            matches = [s["source"] for s in listing["sources"] if s["selection_id"] == args.selection_id]
            if len(matches) != 1 or source_id(matches[0]) != args.selection_id:
                raise SnapshotError("Selection ID missing, duplicated or changed; use an ID from list.")
            result = import_source(args.store, matches[0], Client(), args.force)
        elif args.command == "normalize":
            from .catalog import normalize
            result = normalize(args.store, args.snapshot_id, args.output)
            print(json.dumps(result, indent=2))
            return 2 if result["status"] == "complete_with_quarantine" else 0
        elif args.command == "catalog-inspect":
            from .catalog import inspect_catalog
            result = inspect_catalog(args.directory)
        elif args.command == "standard":
            from .catalog import inspect_catalog, connect, attach, standard_view
            inspect_catalog(args.directory)
            with connect() as db:
                attach(db, args.directory)
                standard_view(db)
                query = "SELECT * FROM standard_legality"
                params = []
                if args.platform:
                    query += " WHERE platform = ?"
                    params.append(args.platform)
                cursor = db.execute(query + " ORDER BY printing_id, platform", params)
                names = [c[0] for c in cursor.description]
                while rows := cursor.fetchmany(1000):
                    for row in rows:
                        print(json.dumps(dict(zip(names, row)), ensure_ascii=False))
            return 0
        else:
            result = inspect(args.store, args.snapshot_id)
        print(json.dumps(result, indent=2))
        return 0
    except (OSError, ValueError, KeyError, TypeError, duckdb.Error) as error:
        print(f"mtg-data: {error}", file=sys.stderr)
        return 1
    except KeyboardInterrupt:
        print("mtg-data: interrupted; unpublished staging files are not successful snapshots.", file=sys.stderr)
        return 130


if __name__ == "__main__":
    sys.exit(main())
