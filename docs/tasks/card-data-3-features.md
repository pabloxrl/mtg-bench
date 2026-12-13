# Make card analysis and feature experiments easy with DuckDB

## Acceptance

Data-only requirement: use structured card fields and text only. Do not download, store, display or process card images/artwork, run OCR, generate image embeddings, or add vision-model/image-processing dependencies. Card faces mean per-face textual/rules records, not images. Raw upstream JSON may retain image URL strings as unchanged source evidence, but never dereference them or export them as research features. Normalized catalogs, tutorials and embeddings must exclude image/artwork fields.

Provide documented DuckDB-backed CLI queries and an executable walkthrough for inspecting one card, filtering a pinned Standard cohort, mana/color/type distributions, multiface inspection and comparing catalog revisions. Commands must work from a small fixture without network and from the recorded live snapshot with no code edits. Preserve explanatory help and actionable errors.

Implement versioned structured features from raw/normalized data with missing-value masks and symbolic-value handling. Add a deterministic full-card text template including costs, types, colors, stats, ordered faces and rules text, with optional name exclusion. Never rely on rules text alone for vanilla creatures.

Create reproducible evaluation/split manifests grouping all printings/faces of a gameplay identity to prevent duplicate leakage, with explicit seeds and dataset hashes. Optional temporal/functional-equivalence splits must state assumptions and use only archived data. Exclude popularity/prices from gameplay features unless separately selected; exclude artwork/image features entirely. Tests cover repeatability, no train/test identity overlap and template invalidation. Do not add a hosted database, new engine mechanics or a policy trainer.

## Delivery requirements

Read AGENTS.md, docs/card-data-plan.md and the assigned predecessor results. This is the next research-data milestone after full two-deck verification, not new Standard gameplay. Keep the engine in Rust; a pinned Python/DuckDB research package is allowed. All preceding formal proofs remain required. Add meaningful offline checks to ./scripts/verify and corresponding monorepo targets; record explicit live source/model integration evidence separately.

Use nv-symphony's verification and fresh independent review, then locally gated automatic integration. All commits use pabloxrl. Keep one <!-- nv-symphony-workpad --> comment and read .nv-evidence/integration-feedback.json on resume. Do not modify the controller/queue/policy to bypass dependencies or validation. No new game mechanics, policy trainer, graphical UI, paid inference service or runtime database.

## Dependency

Requires #11 integrated with locally verified evidence. The first card-data task must wait for formal-verification milestone completion at #9.
