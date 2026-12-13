# Capture reproducible Scryfall source snapshots

## Acceptance

Data-only requirement: use structured card fields and text only. Do not download, store, display or process card images/artwork, run OCR, generate image embeddings, or add vision-model/image-processing dependencies. Card faces mean per-face textual/rules records, not images. Raw upstream JSON may retain image URL strings as unchanged source evidence, but never dereference them or export them as research features. Normalized catalogs, tutorials and embeddings must exclude image/artwork fields.

Create the offline data package/CLI boundary with pinned dependencies and normal monorepo checks. Discover current Scryfall bulk exports and import Oracle Cards and, when selected, Default Cards using streaming I/O, atomic publication, source metadata, SHA-256, schema/parser version and explicit immutable snapshot IDs. Do not overwrite prior snapshots or commit bulk payloads/model assets.

Provide explicit list/import/inspect operations with helpful errors, descriptive user agent, provider-compliant request pacing, bounded retry/backoff for transient failures/429 and no infinite retry. Handle truncated/malformed downloads and interrupted writes without publishing a successful manifest. Reimport of the same selected snapshot is idempotent and content-addressed. A forced refresh creates new provenance rather than mutating old evidence.

Include small checked-in representative upstream fixtures and offline tests for manifests, hashes, retries, interruption and unknown fields. Record a real live bulk import receipt (timestamp/hash/count, no full payload in Git) separately from offline verification. Do not hardcode a current bulk download URL. Read current provider guidance when implementing. No engine behavior change or embeddings yet.

## Delivery requirements

Read AGENTS.md, docs/card-data-plan.md and the assigned predecessor results. This is the next research-data milestone after full two-deck verification, not new Standard gameplay. Keep the engine in Rust; a pinned Python/DuckDB research package is allowed. All preceding formal proofs remain required. Add meaningful offline checks to ./scripts/verify and corresponding monorepo targets; record explicit live source/model integration evidence separately.

Use nv-symphony's verification and fresh independent review, then locally gated automatic integration. All commits use pabloxrl. Keep one <!-- nv-symphony-workpad --> comment and read .nv-evidence/integration-feedback.json on resume. Do not modify the controller/queue/policy to bypass dependencies or validation. No new game mechanics, policy trainer, graphical UI, paid inference service or runtime database.

## Dependency

Requires #9 integrated with locally verified evidence. The first card-data task must wait for formal-verification milestone completion at #9.
