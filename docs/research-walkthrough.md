# From a card archive to research neighbors

This milestone enables **research on Standard cards**, not full Standard gameplay
or policy training. The playable engine still supports exactly the two teaching
decks (14 named cards). Everything here uses structured fields and text; no card
images, OCR, image embeddings or vision dependencies are used.

## Try the small example

From the repository root, install the pinned Python 3.14.3 environment. The optional
model lock adds CPU inference, not a hosted API. Large artifacts stay in ignored
`.artifacts/`; never commit source archives, weights, feature dumps or vectors.

```sh
python3.14 -m venv .artifacts/data-venv
.artifacts/data-venv/bin/pip install --require-hashes \
  -r research/requirements.txt -r research/model-requirements.txt
export PYTHONPATH=research
PY=.artifacts/data-venv/bin/python
$PY -m mtg_data model-download --model-cache .artifacts/models
$PY research/walkthrough.py --fixture research/tests/fixtures/bridge.jsonl \
  --output .artifacts/walkthrough-fixture --model-cache .artifacts/models \
  --receipt .artifacts/walkthrough-fixture-receipt.json
```

The fixture contains text-only projections of the 14 supported cards plus **Druid
of the Cowl**, taken from the pinned live archive. Fixture legality is illustrative:
its source timestamp is synthetic and its observation date is the local import
date. It is not independent historical evidence. The runner imports the fixture
through the real snapshot pipeline, verifies its hash, normalizes Parquet, queries
paper Standard, exports features and the bridge, runs **actual MiniLM CPU inference**,
finds neighbors and checks a cache rerun. It also checks that an engine-import
request for Druid of the Cowl fails.

The final line prints the catalog directory. Set `CAT` to that directory, then
explore each step (all commands after model download are offline):

```sh
CAT=.artifacts/walkthrough-fixture/fixture/catalogs/<printed-catalog-id>
$PY -m mtg_data catalog-inspect "$CAT"
$PY -m mtg_data query "$CAT" standard --platform paper
$PY -m mtg_data query "$CAT" card --card 'Grizzly Bears'
$PY -m mtg_data features "$CAT" > .artifacts/features.json
$PY -m mtg_data bridge "$CAT" > .artifacts/engine-bridge.json
$PY -m mtg_data bridge "$CAT" --card 'Grizzly Bears' --require-supported
$PY -m mtg_data bridge "$CAT" --card 'Druid of the Cowl'
# Deliberately returns exit 1 with an unsupported-import explanation:
$PY -m mtg_data bridge "$CAT" --card 'Druid of the Cowl' --require-supported
$PY -m mtg_data embed "$CAT" --kind text --standard \
  --observed-date <catalog-observed-date> --output .artifacts/vectors
$PY -m mtg_data similar "$CAT" .artifacts/vectors/<artifact-id>.json \
  --card 'Druid of the Cowl' --standard --observed-date <catalog-observed-date>
```

Use the exact `observed_at` date from `catalog-inspect`/query output. A different
date is rejected; this is a dated provider observation, not a reconstruction of
past legality. The vector command prints its artifact path. Neighbors report
source facts and scores; similarity alone never grants engine support. Use
`bridge --card` to check implementation and proof status independently.

## Use a live pinned archive

First [capture and inspect a source snapshot](source-snapshots.md). `list` saves a
selection with versioned URLs; explicitly choose its Oracle Cards selection ID.
Do not silently substitute the newest URL for a recorded archive.

```sh
$PY -m mtg_data list --output .artifacts/selection.json
$PY -m mtg_data import --selection-file .artifacts/selection.json \
  --selection-id <oracle-selection-id>
$PY -m mtg_data inspect <snapshot-id>
$PY research/walkthrough.py --source-store .artifacts/scryfall \
  --snapshot <snapshot-id> --output .artifacts/walkthrough-live \
  --model-cache .artifacts/models --receipt .artifacts/walkthrough-live-receipt.json
```

For exact replay of our live run, retain the archive from the
[source import receipt](evidence/scryfall-live-import.json): snapshot
`71fe44e1c19ba97ed86f712df56bea7d0f8738c68ca6cf364751790fefca081a`, raw SHA-256
`e859b6af5e03d46539f0635d718cfdc6716ce03c8cef7f7d32454de8f36c680d`.
Our run re-inspected and freshly normalized this existing **live** archive; it did
not claim another upstream fetch. An upstream URL may expire. A new fetch also
has a new observation identity; replay the retained snapshot for identical IDs.
The current bridge deliberately rejects changed supported gameplay facts and
ambiguous versions; review and full refinement validation are required before
updating pins. Unrelated new catalog cards remain unsupported.

The [fixture receipt](evidence/research-walkthrough-fixture.json) and
[live receipt](evidence/research-walkthrough-live.json) record source/catalog,
feature, bridge and vector identities, actual model revision and file hashes,
generated/reused counts, dates, CPU thread/batch settings and elapsed times.
The live catalog has 39,412 cards and 5,460 observed paper Standard revisions.
The full run took 310.653 seconds; real text generation took 219.651 seconds
(5,460 generated, zero reused), and the validated rerun reused all 5,460 vectors
in 8.477 seconds. The 15-card fixture took 2.589 seconds, including four real
vectors. These measurements used two CPU threads with other checks overlapping.
The runner writes full features and bridge manifests outside Git. Only small
reproducibility receipts are checked in. The earlier
[embedding experiment](card-embeddings.md) compares lexical, structured and real
text baselines with identity-held-out diagnostics; similarity is not synergy,
strength or an optimal-play claim.

## What the bridge guarantees

`data/engine-bridge.json` is a reviewed allowlist, not generated executable rules.
Its 14 Oracle identities and full gameplay-content hashes come from the pinned
source. Every export checks the complete supported set, names, mana costs,
land/vanilla-creature types, stats, colors, identity and rules text against both
the source pin and the existing Rust definitions. Rust represents the relevant
land/creature distinction via its closed catalog; subtypes remain source facts,
not new runtime mechanics. Unsupported imports, missing cards, duplicate names
with different identities, multiple gameplay revisions and changed facts fail
closed. Printing, price and legality changes do not change engine IDs.

The manifest separates:

- **Standard legality:** dated, platform-qualified provider statuses, including
  banned/not legal; this does not establish implemented behavior.
- **Implementation:** the reviewed executable registry, with stable numeric
  engine IDs. Original decks report `supported_two_deck`; public teaching
  fixtures report `supported_registry_fixture`. The three internal stack spells
  report `supported_internal_fixture`, which does not make them public CLI deck
  choices. Other catalog identities have no engine ID.
- **Proof:** references to the actual `proofs/coverage.json` rule/theorem registry,
  scope, assumptions, trust and exclusions. `registered_refinement` means a
  registry reference, **not that the bridge command ran Lean**. The unchanged
  runtime, extraction artifacts, Lean sources, coverage and checking scripts are
  bound by SHA-256 and a combined revision hash. Fresh `./scripts/verify` and
  independent review receipts bind the delivered commit to successful checks.

Python ingestion and Rust `Card::named` remain tested, explicitly unverified
parsing boundaries. No new formal boundary or runtime code is introduced. There
is no database access, vector computation or Oracle interpretation in a game
transition. Never infer that all catalog cards are formally verified.

`./scripts/check-data`, `//research:bridge_test` and `./scripts/verify` include the
offline rejection/stability tests. `//research:walkthrough` runs the same tutorial
with the locked model dependencies; supply absolute paths and `--repo` for the
checkout. It needs already downloaded model weights. Offline verification never
downloads weights or contacts Scryfall. Full verification still runs Cargo,
Bazel, CLI smoke, genuine extraction and all accumulated Lean/refinement audits.

To play the unchanged game, follow the [README](../README.md); the catalog is
not a deck importer. `./scripts/smoke-cli` exercises the current terminal flow.
