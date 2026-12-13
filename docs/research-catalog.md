# Normalize an archived snapshot

The catalog is research data. Importing a card grants no engine support or proof
coverage. The Rust runtime and all two-deck refinement checks remain unchanged.
The [experiment walkthrough](card-experiments.md) adds DuckDB queries, features and
identity-grouped splits. The [complete walkthrough](research-walkthrough.md) adds real local embeddings and the checked two-deck bridge.

Use Python 3.14.3 and DuckDB **1.4.3**, the only added dependency (Parquet read/write,
SQL validation and an in-process query engine; no database server). Wheels/source
hashes are locked in `research/requirements.txt`, shared with Bazel. Install once:

```sh
python3.14 -m venv .artifacts/data-venv
.artifacts/data-venv/bin/pip install --require-hashes -r research/requirements.txt
export PYTHONPATH=research
.artifacts/data-venv/bin/python -m mtg_data normalize <snapshot_id>
.artifacts/data-venv/bin/python -m mtg_data catalog-inspect .artifacts/catalogs/<catalog_id>
.artifacts/data-venv/bin/python -m mtg_data standard .artifacts/catalogs/<catalog_id> --platform paper
```

First [capture a source snapshot](source-snapshots.md). `--store` precedes the
command; `normalize --output` selects the catalog parent directory. Oracle Cards
and Default Cards are normalized **separately**, never implicitly joined. Oracle
exports contain representative printings, not all printings. Select Default for
printing research. Cross-snapshot queries must retain `snapshot_id`.

Bazel offers the same CLI and tests: `./scripts/bazel run //research:cli -- --help`
and `./scripts/bazel test //research:all`. Use absolute artifact paths with Bazel.
`./scripts/check-data` uses the local venv, or `MTG_DATA_PYTHON` when set; without
a venv it runs the same tests through the pinned Bazel toolchain. `./scripts/verify`
includes these checks and every existing Rust/Lean gate. Tests use local gzip
fixtures, never source APIs or models; installing pinned tools may need network.

## Identity and schema v1

`research/mtg_data/catalog.py:SCHEMAS` is the explicit ordered physical schema.
All five files are genuine Zstandard-compressed Parquet, including empty tables.
Strings are VARCHAR, string arrays VARCHAR[], indexes INTEGER/BIGINT, numeric
convenience columns DOUBLE. Nullability is retained; required keys are validated
separately. Normalizer `scryfall-text-v2` invalidates the pre-review v1 artifacts that retained
card-back design IDs. The manifest embeds schema, keys, normalizer version, full source
manifest, per-table counts, physical SHA-256 and deterministic logical SHA-256.
The logical hash covers canonical newline-delimited typed rows in source order.
This promises repeatability for the **same archive**, not reorder-invariant hashes
or cross-DuckDB-version byte identity. A transformation change requires a new
normalizer/schema version after v1 ships.

| Table | Unique key (each starts with snapshot_id) | Meaning |
| --- | --- | --- |
| cards | oracle_id, card_version | Observed gameplay revision; representative source printing/record/hash |
| faces | oracle_id, card_version, face_index | Ordered textual face, starting at zero; card foreign key |
| printings | printing_id | Provider `id`; card foreign key and source record/hash |
| legalities | printing_id, format | Provider observation; printing and card foreign keys |
| quarantine | source_record | Rejected record reason, source ID/hash, optional printing ID |

Provider IDs are opaque nonempty strings, never names. `oracle_id` is the gameplay
identity. `card_version` hashes the exact presence-sensitive projection in
`GAME_FIELDS` and ordered `FACE_FIELDS`: names/layout, mana and rules text, stats,
colors/identity, keywords and modifiers. Printing IDs, price, release, artwork,
legality and promotional metadata do not change this revision hash. It is an
observed content revision, not an upstream revision number or semantic equivalence
proof. Future unknown fields are preserved in sanitized printing JSON, but are
not silently promoted into this versioned gameplay projection.

One Oracle ID can have **multiple observed revisions in one snapshot** (e.g.
inconsistent provider text across printings). They remain distinct card rows,
never last-write-wins. Every printing points to its actual observed revision.
Reprints with identical gameplay projections share a card row. The first source
record is its representative; every printing retains its own complete sanitized
raw object, including face-level unknown fields. Layout and ordered face arrays
are preserved. Single-face records get face index 0 from their top-level textual
fields; a null/absent `card_faces` remains distinguishable in raw/gameplay JSON.

Records lacking top-level Oracle identity (including possible reversible-card
provider exceptions with only face identities) are quarantined. No identity is
invented by concatenating face IDs or names. Duplicate printing IDs, malformed
fields and empty/non-object face arrays are also quarantined with line number and
canonical raw-object hash. Source snapshots retain the full original record.
Other layouts, tokens and art-series objects may have structured textual rows;
this is not a claim that they are playable cards.

Validation checks unique/non-null keys, all foreign keys, contiguous face order,
physical schemas and hashes, snapshot identities and source row reconciliation:
`input_records = printings + quarantine`. A duplicate occurrence counts as a
rejected record; the first valid occurrence is retained. The immutable catalog
is atomically published only after validation. If any record is quarantined,
`normalize` returns **exit 2**, and the manifest says `complete_with_quarantine`.
Review `quarantine.parquet`; do not treat it as a complete clean catalog. Hash or
source-integrity failures publish nothing. Concurrent/repeated calls verify and
reuse the first complete result; corrupt outputs are never overwritten.

## Text, nulls and exclusions

Exact strings retain `{X}`, hybrid/Phyrexian symbols, Unicode, line breaks, `*`,
`1+*`, loyalty and defense. Numeric power/toughness are optional derived columns;
symbolic or non-finite interpretations become null, never replace the strings.
Colors and color identity are separate. Missing and explicit null both project
to SQL NULL, while raw JSON distinguishes missing, null, empty string and empty
array. Typed columns are convenience projections, not replacements for raw JSON.

Artwork/image keys are removed recursively from all normalized JSON, including
unknown nested objects: image, artwork, art, illustration, artist, watermark,
frame, border-color, full-art and `card_back_id` design metadata. Everything else, including unknown
non-artwork fields, is retained in printing `raw_json`. The immutable compressed
source retains original image URL strings; only hashes/provenance refer back to
that evidence. No URL in a card record is dereferenced. No artwork is downloaded,
processed, displayed, used as a feature or passed to a model. There is no OCR,
vision dependency or image embedding. Fixtures illustrate normal, split,
transform, modal multiface, variable stats and absent fields with synthetic IDs.

## Standard is an observation, not historical reconstruction

Every source format/status is retained per printing, including legal, banned,
restricted, not_legal and unknown. Unrecognized statuses map to `unknown` with
`raw_status` preserved. Missing/null/empty legality objects produce an explicit
unknown Standard row; printing raw JSON retains which case occurred. No release
date or set-code test determines membership.

`observed_at` is the snapshot fetch completion timestamp and
`source_updated_at` is the provider's export timestamp. Neither is asserted to be
a ban's effective date. New snapshots add observations without mutating earlier
catalogs; offline tests exercise legal-to-banned changes and unchanged old bytes.
This does not reconstruct unobserved historical legality.

`standard` reads an ephemeral DuckDB `standard_legality` view and emits JSONL,
including **all statuses**. Filter status='legal' explicitly for membership.
The view attaches each printing's provider `games` list, producing paper, mtgo,
or `arena_format_unspecified` rows; absent/empty games becomes `unspecified`.
Printing availability is not a complete card-level platform availability claim.
All legality rows say `provider_format_unspecified` and the view labels authority
`provider_reported_not_independently_verified`. It does not infer a BO1/BO3 rule
from Scryfall's generic `standard` field, nor blend different printing observations.

The official [Standard page](https://magic.wizards.com/en/formats/standard) and
[banned/restricted list](https://magic.wizards.com/en/banned-restricted-list) were
read on 2026-12-13 as an independent scope check. They establish that format and
platform matter: the banned list explicitly qualifies Leyline of Resonance for
Arena Best-of-One. This catalog deliberately retains that uncertainty; it does
not override provider observations or claim that all rows were independently
verified. Separate live receipts record sampled comparisons, discrepancies and
source hashes. Current official pages cannot validate historical snapshot bans.
