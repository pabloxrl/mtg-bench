# Normalize cards, faces, printings and dated legality into Parquet

## Acceptance

Data-only requirement: use structured card fields and text only. Do not download, store, display or process card images/artwork, run OCR, generate image embeddings, or add vision-model/image-processing dependencies. Card faces mean per-face textual/rules records, not images. Raw upstream JSON may retain image URL strings as unchanged source evidence, but never dereference them or export them as research features. Normalized catalogs, tutorials and embeddings must exclude image/artwork fields.

Build explicit versioned Parquet schemas and normalization from immutable source snapshots. Define gameplay/card-version/printing identities and key cardinalities, including source exceptions; never use card names as primary keys. Produce cards, faces, printings and legalities tables with provenance/content hashes, unique keys, referential checks and row-count reconciliation.

Preserve multiface order/layout, exact mana symbols, symbolic stats (including *), color identity versus color, raw values, null versus empty and unknown-source fields. Add optional parsed numeric values without losing raw strings. Report/quarantine invalid normalization explicitly and avoid silently skipping data. Include examples of normal, split, transform/modal multiface, variable-stat and absent-field records.

Provide a dated Standard legality view qualified by platform where applicable; distinguish legality statuses and observed snapshot date. Do not reconstruct unavailable historical legality or identify legality solely from set release. Offline tests demonstrate legality changes between two snapshots without rewriting old results. Repeated normalization of the same input produces the same logical rows/hashes. Document provider-reported versus independently checked facts. No assumption that imported cards can be played by the engine.

## Delivery requirements

Read AGENTS.md, docs/card-data-plan.md and the assigned predecessor results. This is the next research-data milestone after full two-deck verification, not new Standard gameplay. Keep the engine in Rust; a pinned Python/DuckDB research package is allowed. All preceding formal proofs remain required. Add meaningful offline checks to ./scripts/verify and corresponding monorepo targets; record explicit live source/model integration evidence separately.

Use nv-symphony's verification and fresh independent review, then locally gated automatic integration. All commits use pabloxrl. Keep one <!-- nv-symphony-workpad --> comment and read .nv-evidence/integration-feedback.json on resume. Do not modify the controller/queue/policy to bypass dependencies or validation. No new game mechanics, policy trainer, graphical UI, paid inference service or runtime database.

## Dependency

Requires #10 integrated with locally verified evidence. The first card-data task must wait for formal-verification milestone completion at #9.
