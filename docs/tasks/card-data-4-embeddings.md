# Add reproducible local card embeddings and similarity experiments

## Acceptance

Data-only requirement: use structured card fields and text only. Do not download, store, display or process card images/artwork, run OCR, generate image embeddings, or add vision-model/image-processing dependencies. Card faces mean per-face textual/rules records, not images. Raw upstream JSON may retain image URL strings as unchanged source evidence, but never dereference them or export them as research features. Normalized catalogs, tutorials and embeddings must exclude image/artwork fields.

Choose and pin a small CPU-friendly local text embedding model (exact weights/tokenizer revision and documented source), preserving an offline lexical baseline. Implement explicit model download/cache and configurable batch execution. No automatic hosted/paid API calls and no credential requirement. Generate actual embeddings for the pinned research cohort and record a real model smoke receipt; mocks may test orchestration but cannot stand in for that run.

Version vector artifacts by catalog/card version, representation/input hash, model revision, pooling/normalization, dimension/dtype and generation settings. Provide deterministic identity/order mapping, exact input-based cache invalidation, bounded memory batches and interrupted-run handling. Reject incompatible vectors/dimensions rather than mixing them. Support combined-card embeddings preserving ordered faces; document face-level scope.

Expose exact cosine/similarity queries with card names and source fields, optional Standard/date filters, and runtime-support indicators. Compare structured/lexical/text baselines using the leakage-aware split manifests; report measured results without claiming similarity proves synergy or optimal play. Include meaningful offline tests for cache reuse/change, vector indexing and model metadata, plus actual local-model smoke evidence. No vector database or approximate index until measurements justify it.

## Delivery requirements

Read AGENTS.md, docs/card-data-plan.md and the assigned predecessor results. This is the next research-data milestone after full two-deck verification, not new Standard gameplay. Keep the engine in Rust; a pinned Python/DuckDB research package is allowed. All preceding formal proofs remain required. Add meaningful offline checks to ./scripts/verify and corresponding monorepo targets; record explicit live source/model integration evidence separately.

Use nv-symphony's verification and fresh independent review, then locally gated automatic integration. All commits use pabloxrl. Keep one <!-- nv-symphony-workpad --> comment and read .nv-evidence/integration-feedback.json on resume. Do not modify the controller/queue/policy to bypass dependencies or validation. No new game mechanics, policy trainer, graphical UI, paid inference service or runtime database.

## Dependency

Requires #12 integrated with locally verified evidence. The first card-data task must wait for formal-verification milestone completion at #9.
