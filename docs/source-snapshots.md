# Archive a source, then work offline

The research package captures Scryfall's Oracle Cards and optionally Default Cards.
It does not change runtime card support or any two-deck proof. [Normalized Parquet catalogs](research-catalog.md) are implemented. Features,
embeddings and an engine bridge remain subsequent tasks.

Use Python **3.14.3** (`research/.python-version`); snapshot capture uses only the
standard library. Catalog normalization uses pinned DuckDB; see the catalog guide
for venv setup (required for the CLI). Bazel pins
`rules_python` 1.9.3 and the same Python interpreter. From the repository root:

```sh
mkdir -p .artifacts
PYTHONPATH=research .artifacts/data-venv/bin/python -m mtg_data list --output .artifacts/sources.json
# Copy the selection_id next to oracle_cards in the output (or default_cards).
PYTHONPATH=research .artifacts/data-venv/bin/python -m mtg_data import \
  --selection-file .artifacts/sources.json --selection-id <selection_id>
PYTHONPATH=research .artifacts/data-venv/bin/python -m mtg_data inspect <snapshot_id>
```

Bazel exposes the same CLI as `./scripts/bazel run //research:cli -- --help`
and the same offline tests as `./scripts/bazel test //research:snapshots_test`.
Bazel runs commands in its runfiles working directory: pass absolute paths for
`--store`, `--output` and `--selection-file` when invoking imports through Bazel.
`./scripts/check-data` runs those tests locally; `./scripts/verify` includes both
entry points alongside every preceding Rust, extraction, Lean and audit check.
The local check selects the catalog venv (or `MTG_DATA_PYTHON`) and checks the exact
patch version, falling back to pinned Bazel tests when no venv exists. Default verification makes
no Scryfall requests or model downloads.

`list` discovers current URLs from `https://api.scryfall.com/bulk-data`. Its output
file is exclusive-create: use a new filename to discover again. A selection ID is
SHA-256 of canonical source metadata, including provider ID, dataset type,
upstream timestamp, URL, compressed size and unknown metadata. Select one source
explicitly; Oracle and Default are never silently combined. Keep the selection
file to reproduce that choice. Scryfall may remove old URLs; an archived local
snapshot remains usable offline, but this tool cannot recover a vanished export.

`import` verifies the selected metadata ID. It streams the gzip archive to an
unpublished directory, checks its compressed size, validates one UTF-8 JSON card
object at a time (at most 4 MiB per record), checks gzip integrity, and computes
SHA-256 over the **exact downloaded compressed bytes**. This is a source hash,
not a gameplay-content hash. It preserves unknown fields, ordered textual faces,
missing fields, symbolic values and raw image URL strings unchanged. Only the
selected bulk JSONL gzip URL on `data.scryfall.io` is fetched; redirects and image
URLs are rejected. There are no image-processing or vision dependencies and no
image downloads, rendering, OCR or image embeddings. Normalized catalogs exclude image/artwork fields; future tutorials and features
must preserve this boundary.

A manifest records schema version, parser version, source metadata, selection ID,
fetch start/completion times, HTTP metadata, byte count, record count and hash.
The normal snapshot ID hashes selection ID + archive hash + schema/parser
versions. One atomic same-filesystem directory rename publishes the archive and
manifest together under `.artifacts/scryfall/snapshots/<snapshot_id>/`.
An interrupted process cannot publish a success before validation; a hard kill
can leave `.pending-*` directories, which are ignored and may be removed when no
import is running. Published snapshots are never overwritten by the CLI.
Concurrent identical imports converge on the first complete, validated snapshot.

Reimporting the same selection first verifies existing local evidence, without
network I/O. `inspect` recomputes size, SHA-256 and card count and checks manifest
identity. Corruption is an error, not an instruction to overwrite evidence.
Use `import ... --force` only for an intentional new observation: it downloads
again and adds a random provenance suffix to the content identity, preserving
old receipts even when bytes are unchanged. A new upstream release requires a
new `list` file and explicit selection. Multiple import processes are not a
shared rate limiter; run network imports sequentially.

## Provider contract checked on 2026-12-13

Read [API headers](https://scryfall.com/docs/api),
[bulk format](https://scryfall.com/docs/api/bulk-data) and
[rate limits](https://scryfall.com/docs/api/rate-limits) when updating the importer.
Current exports use `jsonl_download_uri` and `compressed_size`, and contain gzip
JSON Lines, not a JSON array. Unsupported future formats fail explicitly.

The client sends a descriptive project User-Agent, Accept and identity transport
encoding. Requests are at least 100 ms apart per client. Four attempts total
bound transient transport failures and HTTP 408/429/500/502/503/504 retries;
backoff is 1/2/4 seconds with at least 30 seconds after 429. Retry-After can
lengthen a wait up to 60 seconds; longer requests stop with a try-later error
instead of retrying early. Each attempt has a 60-second socket timeout and
restarts its unpublished file. Permanent HTTP failures stop immediately.

Cache data for at least 24 hours; gameplay research usually needs only weekly
or post-release refreshes. Do not treat bulk prices as current. This research
project is not endorsed by Scryfall. Respect its data-use terms.

## Evidence and fixtures

`research/tests/fixtures/cards.jsonl` is a deliberately small, hand-authored
upstream-shaped fixture: Forest, Grizzly Bears and a textual multiface edge-case
record. IDs are clearly fixtures; it is not represented as a live export.
The companion `upstream-cards.jsonl` contains three unchanged records (Forest,
Grizzly Bears and Delver of Secrets) from the live Oracle receipt. Its raw image
URL strings are retained only as source evidence and never dereferenced. Tests
exercise both fixtures and the actual client, importer and CLI without upstream access.
The separate [live receipt](evidence/scryfall-live-import.json) records real full
bulk imports; it is not a fixture or a substitute for offline verification.
Raw payloads, local selections and model assets belong in ignored `.artifacts/`
and must never be committed. No model integration is claimed by this stage.
