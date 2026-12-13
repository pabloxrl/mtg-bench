# Prove turn progression, cleanup and game outcomes

## Acceptance

Prove Pass/Discard/cleanup and phase transitions implement the closed-pool turn sequence: first-player first-draw skip, subsequent draws, untap active permanents, reset sickness and land allowance, two main phases, empty-combat advancement, mandatory discards to seven, then simultaneous damage removal. Include actor/active-player consistency.

Prove life loss, failed draw from empty library and decision-maker concession select the correct winner/reason, and terminal states are absorbing with empty legal menus. Prove the saturating life representation preserves rules outcomes for this card pool. Prove turn/card/integer bounds on reachable play, distinguishing rules termination from external EOF/decision-budget truncation. Justify forced priority-pass and immediate vanilla-creature resolution equivalence for this pool. Update coverage and whole validity-preservation lemmas, run all checks and independent review.

## Delivery requirements

Read AGENTS.md, docs/formal-verification-plan.md, docs/rules-scope.md and proofs/README.md. Keep all proof claims scoped to the two existing decks, including mirrors. Actual production Rust must be extracted with the pinned Charon/Aeneas toolchain, and Lean must check the stated correspondence. No fake generated code, game-rule axioms, sorry/admit, or silently weakened acceptance. Tests supplement proofs.

Every candidate must pass ./scripts/verify and nv-symphony's fresh independent review before local automatic integration. Use pabloxrl for all commits. Maintain one workpad prefixed <!-- nv-symphony-workpad -->. Update the proof coverage registry and docs with exactly what is newly proved and remaining gaps. Read .nv-evidence/integration-feedback.json on resume. Do not edit the controller, queue or its policy to waive gates.

Predecessors must be integrated into main before this work is dispatched. If a tool limitation remains after concrete fixes/refactors, retain a minimized reproduction and precise evidence rather than marking the rule proved or asking a vague permission question.

## Dependency

Requires #6 integrated with verified evidence before dispatch.
