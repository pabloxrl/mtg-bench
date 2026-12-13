# Next milestone: a card catalog for research

## Outcome

After the two-deck formal-verification milestone is integrated, Symphony will build a reproducible card-data workspace for Standard-oriented experiments. A human should be able to import a pinned public snapshot, query Standard-legal cards, engineer features, generate local embeddings and inspect nearest neighbors with a few documented commands.

This expands the research catalog, not the playable engine. The Rust engine and its verified two-deck scope stay intact. Implementing Standard mechanics, training policies, adding search/undo algorithms or a graphical game UI requires separate tasks.

## Data-only scope

Data-only requirement: use structured card fields and text only. Do not download, store, display or process card images/artwork, run OCR, generate image embeddings, or add vision-model/image-processing dependencies. Card faces mean per-face textual/rules records, not images. Raw upstream JSON may retain image URL strings as unchanged source evidence, but never dereference them or export them as research features. Normalized catalogs, tutorials and embeddings must exclude image/artwork fields.

## Data flow

1. Immutable upstream JSON and a provenance manifest retain the source evidence.
2. Normalized Parquet tables provide the card/face/printing/legality catalog.
3. DuckDB queries, versioned features and train/test splits support experiments.
4. Local embedding artifacts provide reproducible similarity experiments.
5. A checked manifest connects supported catalog versions to existing Rust definitions and proof coverage, without executing Oracle prose.

Keep the engine in Rust. Python is appropriate for the offline ingestion/research CLI with pinned dependencies and monorepo build/test targets. Avoid a database server, hosted vector service or paid model API for this milestone. Exact vector similarity is enough until measurements justify a different index.

## Identity, history and correctness

Use Scryfall as the initial source: Oracle Cards for gameplay identities and Default Cards for printings. Provider identity (`oracle_id`) differs from a printing (`id`) and from a rules revision. Preserve raw upstream objects; record dataset type, source metadata, upstream/fetch times, SHA-256, parser/schema version and observed snapshot ID. A gameplay-content hash is separate from changing printing/price metadata.

Suggested tables: cards, faces, printings, legalities, feature artifacts, embedding artifacts and engine-support manifest. Define exact keys/cardinality and document exceptions before implementation. Cards normally key by snapshot and oracle identity; faces add a version-local face index; printings retain their provider IDs and oracle mapping. Handle provider exceptions without inventing identities from display names or silently losing records.

Preserve multi-face layouts, ordered faces, mana symbols including X/hybrid/Phyrexian, variable power/toughness, colors versus color identity, missing versus empty values, and raw unknown fields. Derived numeric columns must never replace symbolic source values. Validate uniqueness, referential integrity and row-count reconciliation; malformed or unsupported normalization must be reported/quarantined with provenance, not silently discarded.

Standard membership is a dated legality view, with platform qualification where relevant. It is not a permanent boolean or merely membership in a recently released set. Retain the difference between legal, banned, restricted, not legal and unknown as supplied. Current snapshots cannot reconstruct unobserved historical bans/Oracle text. Label provider-reported legality and demonstrate checks against official Standard/banned sources. Keep card legality, runtime support and proof coverage distinct.

## Features and embeddings

Represent a card with both structured fields and a deterministic textual description covering costs, type, colors, stats, ordered faces and Oracle text. Oracle-text-only embeddings miss the current vanilla creatures. Support an optional name ablation. Derive interpretable features first; compare a lexical baseline, a real pinned local text-embedding model and structured/text combinations.

Store embeddings separately by catalog/card version, representation/template hash, model revision, pooling/normalization, vector dimension and dtype. Cache/invalidate by exact input hash. Offer card-level vectors combining ordered faces and a clear path to face-level views. Do not mix vectors from different models or dimensions. Start with a CPU-friendly local model and configurable batches; no automatic paid API calls or credentials.

Split evaluation by gameplay identity rather than printing to avoid reprint leakage. Support time-based cohorts only from actually archived snapshots. Include functional-equivalence groups as optional analysis; semantic similarity is not a claim of tactical strength or card synergy. Static card vectors will later be combined with dynamic state/action observations for learned policies. No policy trainer is part of this milestone.

## Runtime and formal boundary

Immutable card definitions describe base characteristics; per-game instances carry zone/controller/tapped state/damage and other dynamic information. Preserve compact IDs and a reproducible catalog mapping. Research queries and embedding inference never run in a game transition.

Export only an explicit supported-card allowlist to the existing engine bridge. All other Standard catalog entries remain unsupported. Importing a card or compiling its fields cannot mark its behavior proved. Proof references must come from the established coverage registry and bind to the engine/card revision. Keep current deck facts, gameplay behavior, CLI and all formal proofs passing. Future executable abilities need reviewed semantics and their own proof obligations.

## Sequential delivery

| Stage | Result |
| --- | --- |
| 1. Capture source snapshots | Reproducible, streaming, atomic imports and provenance with offline fixtures and a real small/live import receipt |
| 2. Build the research catalog | Typed Parquet schemas, face/printing relations, dated legality views, reconciliation and schema validation |
| 3. Make experiments easy | DuckDB queries, structured features, leakage-aware splits and a human-friendly CLI/tutorial |
| 4. Add local embeddings | Real pinned local model, lexical baseline, cached versioned vectors and exact similarity experiments |
| 5. Connect and demonstrate | Checked bridge for the existing cards, preserved proofs and a complete import-to-query-to-embedding walkthrough |

Every stage depends on the previous stage. Stage 1 depends on verified integration of formal-verification issue #9. Tasks and acceptance live in docs/tasks/card-data-*.md; actual issue IDs and dependencies are in symphony-queue.json. No task in this milestone is labeled ready before its verified predecessors have landed.

## Validation and developer experience

Use one approachable CLI with discoverable help, explicit snapshot selection and useful errors. Documentation must distinguish implemented commands from examples/proposals. Include source schemas/manifests, transformations, tiny representative fixtures and tests in Git. Keep raw full snapshots, text-model weights and generated embeddings in ignored local artifact storage; document an optional future remote artifact location without requiring infrastructure.

Integrate meaningful offline checks into ./scripts/verify and the appropriate Bazel targets. Default verification must not depend on upstream APIs or model downloads. Record separate explicit live-import and actual local-model smoke evidence. Live downloads need a descriptive user agent, current provider guidance, bounded retry/backoff, streaming I/O, atomic completion and content hashes. Don't use canned vectors as evidence of actual embedding integration. Do not omit previous Rust/Bazel/Lean proofs from the gate.

Preserve nv-symphony independent review and locally gated automatic integration. Commit as pabloxrl. No unapproved growth to new game mechanics. A completed data milestone demonstrates easier experiments and trustworthy provenance, not a fully playable or formally verified Standard engine.

## References

- https://api.scryfall.com/bulk-data and https://scryfall.com/docs/api/bulk-data
- https://magic.wizards.com/en/formats/standard
- https://duckdb.org/docs/2.0/data/parquet/overview
- MTGJSON is a documented alternative, not a second silently blended source: https://mtgjson.com/downloads/all-files/

## Tracked work

- [10: Capture reproducible Scryfall source snapshots](https://github.com/pabloxrl/mtg-bench/issues/10) — [task acceptance](tasks/card-data-1-snapshots.md)
- [11: Normalize cards, faces, printings and dated legality into Parquet](https://github.com/pabloxrl/mtg-bench/issues/11) — [task acceptance](tasks/card-data-2-catalog.md)
- [12: Make card analysis and feature experiments easy with DuckDB](https://github.com/pabloxrl/mtg-bench/issues/12) — [task acceptance](tasks/card-data-3-features.md)
- [13: Add reproducible local card embeddings and similarity experiments](https://github.com/pabloxrl/mtg-bench/issues/13) — [task acceptance](tasks/card-data-4-embeddings.md)
- [14: Connect the catalog to supported engine cards and deliver the research walkthrough](https://github.com/pabloxrl/mtg-bench/issues/14) — [task acceptance](tasks/card-data-5-bridge.md)
