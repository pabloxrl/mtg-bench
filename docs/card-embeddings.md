# Local card similarity experiments

These commands compare **text and structured research records**, not playable
Standard cards. They never fetch artwork, inspect images or call a hosted model.
The Rust engine and its existing proofs are unchanged.

## Start offline

Use Python 3.14.3 and the existing catalog from [card experiments](card-experiments.md).
`CAT` below is the directory containing a validated catalog `manifest.json`.

```sh
python3.14 -m venv .artifacts/data-venv
.artifacts/data-venv/bin/pip install --require-hashes -r research/requirements.txt
export PYTHONPATH=research
PY=.artifacts/data-venv/bin/python
$PY -m mtg_data embed "$CAT" --kind lexical --standard --exclude-name
$PY -m mtg_data embed "$CAT" --kind structured --standard --exclude-name
```

Each command prints an `artifact` path. Pass that path to `similar`:

```sh
$PY -m mtg_data similar "$CAT" "$LEXICAL_ARTIFACT" --card 'Llanowar Elves' --count 5 --standard
```

Select an Oracle ID when names are ambiguous. A selection with multiple observed
revisions is rejected instead of guessing. Queries return the exact card version,
name, rules/stats, ordered textual faces, cosine score and runtime-support status.
`unverified_catalog_mapping` and `playable: false` mean this research entry has no
checked runtime mapping in this similarity result; they do not assert that the
engine lacks a similarly named card. Use `bridge --card` as described in the
[complete walkthrough](research-walkthrough.md). Nothing inferred here grants proof coverage.

`--standard` selects provider-reported paper Standard legal revisions in this
archive. `--observed-date YYYY-MM-DD` must match the archive's observation date.
It cannot reconstruct legality on a date for which no snapshot exists. Select a
different archived catalog to query its observation. Source legality remains
provider-reported, as in the catalog tutorial.

## Explicit model installation and download

The optional inference environment adds NumPy, ONNX Runtime and Tokenizers, with
all transitive requirements pinned and hashed in `research/model-requirements.txt`.
The existing offline checks and lexical/structured commands need only DuckDB.
No Torch, vision or image-processing package is required. Tokenizers declares a
Hugging Face Hub dependency, but this implementation never invokes that client,
its inference APIs, login or implicit downloads.

```sh
$PY -m pip install --require-hashes -r research/model-requirements.txt
$PY -m mtg_data model-download --model-cache .artifacts/models
$PY -m mtg_data embed "$CAT" --kind text --standard --exclude-name \
  --model-cache .artifacts/models --batch-size 16 --threads 2
```

The model is Apache-2.0
[sentence-transformers/all-MiniLM-L6-v2](https://huggingface.co/sentence-transformers/all-MiniLM-L6-v2/tree/1110a243fdf4706b3f48f1d95db1a4f5529b4d41),
pinned at revision `1110a243fdf4706b3f48f1d95db1a4f5529b4d41` for both
`onnx/model.onnx` and `tokenizer.json`. `embeddings.MODEL` pins their SHA-256 values.
The allowlist downloads only these two files, streaming at most 100 MiB per file,
with four bounded transport attempts and exponential backoff. Each complete file
must match its hash before atomic publication. Inference rechecks local hashes,
requires the pinned numerical runtime, and uses `CPUExecutionProvider` only.
Missing weights produce a download instruction; inference never downloads them.

MiniLM emits 384-dimensional token features. We mean-pool attention-valid tokens,
combine chunks weighted by their token counts, L2 normalize, and store little-endian
float32-rounded values in JSON. The text is GH-12's labeled full-card representation,
including symbolic costs, vanilla stats and ordered faces. Optional name ablation
removes names and exact self-name mentions. For long cards **all tokens** are
processed in consecutive 254-token chunks plus CLS/SEP within 256-token windows;
this is a documented departure from default sentence-transformers truncation.
Chunk context boundaries can affect similarity. No face-level vector artifact is
implemented: a card has one combined vector, and faces retain their order in its
input. Future face-level keys must include the version-local face index.

## Artifact and interruption contract

The artifact identity includes catalog/source/version provenance, dataset hash,
representation template and per-input hashes, sorted `(oracle_id, card_version)`
mapping, cohort selection, model revision and weight/tokenizer hashes, pooling,
normalization, dimension/dtype, runtime versions, batch size and CPU threads.
Representation/template changes invalidate affected inputs. Different settings
produce different artifacts and caches, even if a particular setting happens not
to change a vector. Identical exact inputs may reuse a vector across cards or
catalogs; the published mapping always binds it to the current card versions.

A cache entry is keyed by exact input hash plus settings and validates its own
vector checksum, shape, finiteness and normalization. Each batch is cached
atomically; the complete artifact appears only after every row succeeds. On
interruption rerun the same command: completed inputs are reused. Abandoned
unpublished temporary files are harmless and can be deleted. Corrupt caches are
reported rather than silently mixed. Artifact readers verify metadata, checksums,
unique sorted identity order and exact current-catalog inputs before querying.
Concurrent identical runs can repeat computation but publish only complete files.

Inference holds at most `--batch-size` cards' pooled outputs and that many
256-token chunks (1–256 configurable). Catalog feature records, mappings and the
final exact-search matrix remain in memory: memory therefore scales with cohort
size. This is a small local research tool, not a constant-memory full-catalog
service. Artifacts, cache and weights live in ignored `.artifacts/`; neither a
vector database nor an approximate index is used. Exact query ties resolve by
stable artifact order. Float32 storage and CPU libraries may differ slightly
across hardware; identity does not promise cross-platform bitwise inference.

## Compare baselines without reprint leakage

```sh
$PY -m mtg_data split "$CAT" --seed 42 > .artifacts/split.json
$PY -m mtg_data embedding-compare "$CAT" \
  "$LEXICAL_ARTIFACT" "$STRUCTURED_ARTIFACT" "$TEXT_ARTIFACT" \
  --split .artifacts/split.json --limit 128
```

Use the same cohort and name-ablation option for all three artifacts. The split
must exactly match the catalog, seed, assignments and printing/face memberships.
Queries are the first 128 sorted held-out revisions by default; candidates are
training identities only. All revisions/reprints of one Oracle identity share a
partition. No baseline is fitted or tuned. Functional equivalents with distinct
Oracle IDs can still cross partitions.

The lexical baseline uses signed SHA-256 token counts in 384 dimensions; hash
collisions are an explicit limitation. The structured baseline hashes labeled
field values and broad/subtype words, preserving face positions. The combination
averages all three cosine scores with fixed equal weights. The measured diagnostic
is top-1 broad card-type overlap with the query. Since types are input fields,
this is a retrieval sanity check, **not an independent quality benchmark**.
Similarity does not establish synergy, strength or optimal play.

The archived cohort run evaluated 128 sorted held-out queries against 4,379
training revisions (seed 42, names excluded):

| Baseline | Top-1 broad type overlap |
| --- | ---: |
| Lexical | 105/128 (82.03%) |
| Structured | 126/128 (98.44%) |
| MiniLM text | 110/128 (85.94%) |
| Equal-score combination | 125/128 (97.66%) |

Text generation covered 5,460 rows: 5,419 generated vectors and 41 exact-input
reuses, in 218.968 seconds on two CPU threads. The finalized comparison took
28.865 seconds including catalog/artifact validation; other local work overlapped
both measurements. These observations do not justify adding an approximate index.
The receipt separates initial actual inference from later cached diagnostics.

## Reproduce the actual model receipt

The checked-in [live receipt](evidence/card-embeddings-live.json) uses the archived
Oracle catalog `ae09135f6dc81520bcc3e46ac67d485f7d3735a11706e8cc420817748ad14756`
from the preceding source/catalog receipts. No new source or image fetch is needed.
After explicit `model-download`, run:

```sh
$PY research/smoke_embeddings.py "$CAT" --output .artifacts/embedding-live \
  --model-cache .artifacts/models --receipt .artifacts/model-smoke.json \
  --card 68954295-54e3-4303-a6bc-fc4547a4e3a3
```

It embeds the entire observed paper Standard cohort, runs identity-split comparison,
records named neighbors and checks a full cache rerun. A fresh output directory
measures generation; rerunning the same directory measures reuse. The receipt
records actual conditions, elapsed times, generated/reused counts and artifact
hashes. The offline unit tests deliberately use mock encoders to exercise failure
recovery; those mocks are never offered as model integration evidence.

`./scripts/check-data`, `./scripts/verify` and `//research:embeddings_test` run the
same offline checks. Bazel also offers `//research:model_cli` and `//research:model_smoke`, using
the same sources and hashed model dependency lock. For example,
`./scripts/bazel run //research:model_cli -- model-download` explicitly fetches
weights; building/testing the targets never does. The lightweight
`//research:cli` and all offline tests still need only DuckDB. Full Rust, Bazel and genuine extraction/Lean checks remain in verification.

The [complete walkthrough](research-walkthrough.md) now provides an explicit
checked catalog-to-runtime bridge. Similarity results themselves do not run that
validation; use `bridge --card` for separate implementation and proof statuses.
