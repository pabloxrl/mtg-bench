# Prove mana payment, land play and creature deployment

## Acceptance

Prove actual payment succeeds iff the hand creature cost is payable from available lands, selects distinct untapped basic lands, meets colored requirements, spends the exact total and leaves all others unchanged. Prove the fixed selection is equivalent for these monocolored vanilla decks to meaningful explicit mana-payment choices.

Prove PlayLand and Cast legality/effects in either main phase: ownership/hand bounds, one-land-per-turn restriction, exact hand-to-board movement, payment tapping, fresh unique ID, zero marked damage and proper entry sickness/tapped flags. Prove no overflow/index failure under reachable invariants, multiset conservation and validity preservation. Include insufficient color/generic mana and illegal index cases in correspondence/rejection lemmas, not only tests. Preserve both deck orderings and mirrors. Update coverage and integrate actual extracted proofs into the full gate.

## Delivery requirements

Read AGENTS.md, docs/formal-verification-plan.md, docs/rules-scope.md and proofs/README.md. Keep all proof claims scoped to the two existing decks, including mirrors. Actual production Rust must be extracted with the pinned Charon/Aeneas toolchain, and Lean must check the stated correspondence. No fake generated code, game-rule axioms, sorry/admit, or silently weakened acceptance. Tests supplement proofs.

Every candidate must pass ./scripts/verify and nv-symphony's fresh independent review before local automatic integration. Use pabloxrl for all commits. Maintain one workpad prefixed <!-- nv-symphony-workpad -->. Update the proof coverage registry and docs with exactly what is newly proved and remaining gaps. Read .nv-evidence/integration-feedback.json on resume. Do not edit the controller, queue or its policy to waive gates.

Predecessors must be integrated into main before this work is dispatched. If a tool limitation remains after concrete fixes/refactors, retain a minimized reproduction and precise evidence rather than marking the rule proved or asking a vague permission question.

## Dependency

Requires #4 integrated with verified evidence before dispatch.
