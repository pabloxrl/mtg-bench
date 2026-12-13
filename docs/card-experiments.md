# Explore cards and prepare an experiment

These commands use local DuckDB 1.4.3 and the existing [pinned research
installation](research-catalog.md). They read text and structured fields only.
They do not grant engine support, infer card strength, or train a policy.
No database server, network connection or model is needed. No new dependency
is added. All commands print JSON; redirect it to an ignored artifact file.

## An executable offline walkthrough

From the repository root, after installing the pinned requirements:

```sh
export PYTHONPATH=research
PY=.artifacts/data-venv/bin/python
mkdir -p .artifacts/experiments
$PY -m mtg_data fixture research/tests/fixtures/catalog.jsonl \
  --output .artifacts/experiments/fixture > .artifacts/experiments/fixture.json
CAT=$($PY -c 'import json; print(json.load(open(".artifacts/experiments/fixture.json"))["directory"])')
$PY -m mtg_data walkthrough "$CAT" > .artifacts/experiments/walkthrough.json
$PY -m mtg_data query "$CAT" card --card o-normal
$PY -m mtg_data query "$CAT" standard --platform paper
$PY -m mtg_data query "$CAT" distributions --platform paper
$PY -m mtg_data query "$CAT" faces --card o-modal
$PY -m mtg_data query "$CAT" compare --other "$CAT"
$PY -m mtg_data features "$CAT" > .artifacts/experiments/features.json
$PY -m mtg_data features "$CAT" --exclude-name > .artifacts/experiments/no-name.json
$PY -m mtg_data split "$CAT" --seed 42 --test-fraction 0.2 > .artifacts/experiments/split.json
```

`fixture` runs the real snapshot and normalization pipeline with a local-only
reader. Its source URL is a provenance placeholder, never requested. Import
provenance records the actual creation time. Reuse the printed directory to pin
subsequent experiments. The fixture has reprints, empty and missing fields,
variable stats, hybrid/Phyrexian costs and ordered split/transform/modal faces.
`walkthrough` chooses deterministic existing card/face examples, runs each query,
builds features and seeded splits, and reports their hashes. If no multiface
card exists it says so. It fails usefully for an empty catalog.

Use the **same commands** on a recorded live catalog by changing `CAT` to its
local directory. For example, the Oracle archive in
[the live catalog receipt](evidence/scryfall-live-catalog.json) normalizes to:

```sh
CAT=.artifacts/catalogs/ae09135f6dc81520bcc3e46ac67d485f7d3735a11706e8cc420817748ad14756
$PY -m mtg_data walkthrough "$CAT"
$PY -m mtg_data query "$CAT" card --card 'Llanowar Elves'
```

If artifacts are stored elsewhere, use that directory; no code edits or new
fetch are needed. Rebuild from the **recorded archived snapshot**, using
`normalize`, if only the source archive remains. A current API download is not
that historical snapshot. No live model integration is claimed in this stage.
The [separate experiment receipt](evidence/card-experiments-live.json) records
actual execution against both predecessor live catalogs.

For two archived revisions, use `query OLD compare --other NEW` or
`walkthrough OLD --other NEW`. Comparison reports added/removed Oracle identities
and changed **sets of card-version hashes**, including inconsistent versions
within a snapshot. A self-comparison is an executable empty-diff sanity check,
not evidence of temporal coverage. Legality-only/printing-only changes do not
change gameplay revisions. This command does not reconstruct historical bans.

Bazel exposes the same CLI: `./scripts/bazel run //research:cli -- query
/absolute/catalog/path standard`. `./scripts/bazel test
//research:experiments_test` exercises the walkthrough, queries, masks, symbols,
revision comparisons, splits and invalidation offline. `./scripts/verify` runs
these and all preceding Rust/Lean checks.

## Query interpretation

Every result binds the catalog, snapshot, observed date and dataset hash.
Catalog schemas, relations and physical hashes are verified before use. A
quarantined catalog is explicitly labeled with its rejection count; its accepted
subset is usable, but not a claim of full source coverage.

The Standard cohort is one row per **Oracle identity plus observed revision**
with at least one archived printing reported `legal` on the selected platform.
Reprints do not multiply distribution counts. Conflicting printing observations
are not resolved by claiming an official ruling: the cohort uses an explicit
existential rule. Use the existing `standard` command for all per-printing
statuses. Arena remains `arena_format_unspecified`, not a BO1 legality claim.

Distributions count exact mana-value (`cmc`), color-array, color-identity-array
and type-line categories, including NULL buckets. Color arrays are not flattened;
a multicolor card occupies one combination category. Type lines are exact source
strings, not an inferred taxonomy. Missing values are never silently zero.
Card names can be ambiguous; `--card` also accepts an Oracle ID and returns all
matching observed revisions. `faces` preserves zero-based face order.

## Features and text contract

`structured-v1` is an allowlist of the catalog's gameplay fields, excluding name
and Oracle prose from structured values. It includes cost, mana value, layout,
types, colors versus identity, indicators, keywords, produced mana, stats and
modifiers. Per-field `missing` marks absent **or null**, while `absent` distinguishes
those cases. Empty strings/arrays are present. Optional numeric stats retain
exact original strings and add `numeric_missing` and `symbolic` flags; `*`,
`1+*`, and unknown symbolic values are not evaluated. `mana_symbols` retains
ordered tokens such as `X`, `W/U`, `B/P` without estimating costs. Numeric helpers
never substitute for source strings. Each card includes ordered face features;
a single-face card gets face 0 from its top-level fields.

`full-card-v1` renders ordered, labeled canonical JSON values: top-level gameplay
fields followed by all explicit faces in source order. `<missing>`, JSON null,
empty string and empty array are distinct. Costs, types, colors, stats and rules
text are included even when rules text is empty: vanilla creatures remain
represented. `--exclude-name` omits name labels and replaces exact case-sensitive
card/face name occurrences in Oracle prose with `<name>` (longest names first).
This is a deterministic ablation, not semantic anonymization: names appearing
as type words or referring to other cards may remain. Structured values never
include a name field.

The template descriptor, field ordering and ablation option determine
`template_hash`; rendered text plus that hash determine `input_hash`. Change the
template version whenever rendering semantics change. The feature version must
change when structured semantics change. The whole artifact has a content hash;
consumer caches must validate it and the exact per-card template/input hash,
not merely Oracle ID. Dataset hashes cover the validated complete catalog
manifest (including source and table hashes). Rebuilding a different snapshot
therefore changes provenance even if a card's exact text cache key is reusable.
Printing metadata, release dates, popularity and prices are not gameplay
features. No artwork/image fields, URLs, OCR or vision dependencies are used.

## Reproducible evaluation splits

`identity-sha256-v1` hashes `[algorithm, seed, oracle_id]` as canonical JSON and
compares its 256-bit integer with `test_fraction * 2^256`. Thus each Oracle ID
gets one partition across all revisions, printings and faces. Assignment is
stable across catalog ordering and newly added identities for the same seed
and fraction. Explicit printing and face membership records let consumers join
by Oracle ID and verify coverage; never split those rows independently.
The manifest includes the seed, fraction, algorithm, dataset hash and content
hash. Fractions are approximate; small datasets can have an empty partition.
Consumers must check counts for their evaluation instead of silently resampling.

Oracle identity is the grouping assumption, not a proof of functional
uniqueness. Different Oracle IDs with equivalent behavior can cross partitions.
No functional-equivalence or temporal split is implemented, and no release date
is treated as evidence of historical text. Evaluations should select their
cohort explicitly and retain its pinned catalog; this command partitions the
entire accepted catalog, so filtered views inherit the same assignments.

Continue with [local card embeddings and exact similarity](card-embeddings.md)
for explicit CPU model download, offline baselines and identity-split diagnostics.
