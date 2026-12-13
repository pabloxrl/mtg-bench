# Extract the actual engine and establish the two-deck proof foundation

## Acceptance

Inventory every rules-reachable function (including initialization, legal_actions/apply/observe and their helpers); specify the trusted/excluded boundary. Produce a machine-readable coverage registry with Rust symbols, generated declarations, spec/theorem names, assumptions and status. Every rule row in docs/formal-verification-plan.md must be present. No false verified status.

Build reproducible Charon/Aeneas extraction for the actual engine call graph and compile the generated Lean. It is acceptable to leave unproved declarations explicitly unverified at this stage; it is not acceptable to hide game logic behind opaque/external axioms. Resolve unsupported constructs with runtime refactors and typed errors where appropriate, preserving game behavior. If full extraction is genuinely blocked, record minimized diagnostics and do not claim this stage complete; preserve useful partial work and keep pursuing it.

Define the Lean specification types, state relation and validity predicate, including card multisets, unique IDs, phase/actor conditions, combat references and counters. Prove concrete extracted catalog/deck/player properties (deck size/composition and player-other involution) and retain existing life/lethal correspondence. Document proof architecture for the next stages. No standalone spec theorem can count as Rust refinement. Wire extraction, generated compilation, these proofs and registry checks into scripts/verify; it must fail on stale source/generated files or invalid proved entries. Root scope is two existing decks only; no new gameplay features.

## Delivery requirements

Read AGENTS.md, docs/formal-verification-plan.md, docs/rules-scope.md and proofs/README.md. Keep all proof claims scoped to the two existing decks, including mirrors. Actual production Rust must be extracted with the pinned Charon/Aeneas toolchain, and Lean must check the stated correspondence. No fake generated code, game-rule axioms, sorry/admit, or silently weakened acceptance. Tests supplement proofs.

Every candidate must pass ./scripts/verify and nv-symphony's fresh independent review before local automatic integration. Use pabloxrl for all commits. Maintain one workpad prefixed <!-- nv-symphony-workpad -->. Update the proof coverage registry and docs with exactly what is newly proved and remaining gaps. Read .nv-evidence/integration-feedback.json on resume. Do not edit the controller, queue or its policy to waive gates.

Predecessors must be integrated into main before this work is dispatched. If a tool limitation remains after concrete fixes/refactors, retain a minimized reproduction and precise evidence rather than marking the rule proved or asking a vague permission question.
