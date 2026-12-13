"""Run with python -m mtg_data (PYTHONPATH=research in the checkout)."""
import argparse
import json
from pathlib import Path
import sys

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
    args = parser.parse_args(argv)
    try:
        if args.command == "list":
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
        else:
            result = inspect(args.store, args.snapshot_id)
        print(json.dumps(result, indent=2))
        return 0
    except (OSError, ValueError, KeyError, TypeError) as error:
        print(f"mtg-data: {error}", file=sys.stderr)
        return 1
    except KeyboardInterrupt:
        print("mtg-data: interrupted; unpublished staging files are not successful snapshots.", file=sys.stderr)
        return 130


if __name__ == "__main__":
    sys.exit(main())
