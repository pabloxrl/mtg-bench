# Prove game initialization, shuffle preservation and London mulligans

## Acceptance

Using the extracted production code and the foundation state relation, prove deck initialization, life 20, opening seven cards and 33-card library, card-multiset preservation, deterministic shuffle semantics, and shuffle permutation/termination properties. Account for wrapping PRNG arithmetic and rejection sampling without asserting ideal or cryptographic randomness.

Prove Keep/Mulligan/Bottom plus advance_mulligan refine the pinned London mulligan interpretation: public declaration order, kept-player exclusion, redraw timing, seven-card redraw, count limit, selected bottom count/order and transition to first main. Prove initialized state validity and preservation of relevant invariants for every opening action. If current implementation differs from the intended rule, correct it with regression evidence. Quantify over all seeds and both deck choices, not a sampled list. Any loop-termination or randomness assumption must be explicitly classified and cannot remain a hidden completion gap. Connect exported Rust functions to these results, update the coverage registry and run the complete verification/review gates.

## Delivery requirements

Read AGENTS.md, docs/formal-verification-plan.md, docs/rules-scope.md and proofs/README.md. Keep all proof claims scoped to the two existing decks, including mirrors. Actual production Rust must be extracted with the pinned Charon/Aeneas toolchain, and Lean must check the stated correspondence. No fake generated code, game-rule axioms, sorry/admit, or silently weakened acceptance. Tests supplement proofs.

Every candidate must pass ./scripts/verify and nv-symphony's fresh independent review before local automatic integration. Use pabloxrl for all commits. Maintain one workpad prefixed <!-- nv-symphony-workpad -->. Update the proof coverage registry and docs with exactly what is newly proved and remaining gaps. Read .nv-evidence/integration-feedback.json on resume. Do not edit the controller, queue or its policy to waive gates.

Predecessors must be integrated into main before this work is dispatched. If a tool limitation remains after concrete fixes/refactors, retain a minimized reproduction and precise evidence rather than marking the rule proved or asking a vague permission question.

## Dependency

Requires #3 integrated with verified evidence before dispatch.
