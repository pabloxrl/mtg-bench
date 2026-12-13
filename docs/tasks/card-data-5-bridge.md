# Connect the catalog to supported engine cards and deliver the research walkthrough

## Acceptance

Data-only requirement: use structured card fields and text only. Do not download, store, display or process card images/artwork, run OCR, generate image embeddings, or add vision-model/image-processing dependencies. Card faces mean per-face textual/rules records, not images. Raw upstream JSON may retain image URL strings as unchanged source evidence, but never dereference them or export them as research features. Normalized catalogs, tutorials and embeddings must exclude image/artwork fields.

Create a reproducible bridge manifest linking catalog identities/versions to the existing Rust card definitions and their actual proof coverage. Export/validate only the explicit existing two-deck supported allowlist; every other catalog card remains unsupported. Check all existing names/costs/types/stats against pinned source data, reject changed gameplay facts requiring review, and retain separate Standard-legality, implementation and proof statuses.

Do not replace proven runtime behavior with unverified generated code. Any necessary generation/refactor must preserve the complete established refinement gate and bind proof evidence to the exact runtime/card revision. No database lookup, embedding computation or Oracle prose interpretation in game transitions. Verify stable mappings and explicit rejection of unsupported engine imports; prove any changed formal boundary rather than weakening checks.

Deliver a concise human-friendly end-to-end tutorial: import/inspect snapshot, query a dated Standard pool, extract features, generate real local vectors, find neighbors and inspect why a card is unsupported. Run the tutorial against fixture and live pinned data, record reproducibility manifests/performance conditions, and keep large data/model/vector artifacts outside Git. Show current CLI gameplay still works and all accumulated Rust/Bazel/Lean/data checks pass. Clearly state the milestone enables research on Standard cards but does not implement full Standard gameplay or train a policy.

## Delivery requirements

Read AGENTS.md, docs/card-data-plan.md and the assigned predecessor results. This is the next research-data milestone after full two-deck verification, not new Standard gameplay. Keep the engine in Rust; a pinned Python/DuckDB research package is allowed. All preceding formal proofs remain required. Add meaningful offline checks to ./scripts/verify and corresponding monorepo targets; record explicit live source/model integration evidence separately.

Use nv-symphony's verification and fresh independent review, then locally gated automatic integration. All commits use pabloxrl. Keep one <!-- nv-symphony-workpad --> comment and read .nv-evidence/integration-feedback.json on resume. Do not modify the controller/queue/policy to bypass dependencies or validation. No new game mechanics, policy trainer, graphical UI, paid inference service or runtime database.

## Dependency

Requires #13 integrated with locally verified evidence. The first card-data task must wait for formal-verification milestone completion at #9.
