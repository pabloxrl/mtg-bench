# Prove legal actions, rejection atomicity and player information boundaries

## Acceptance

Prove the shipped legal_actions and apply interface is sound/complete against the rules relation (including phase/actor checks), with completeness interpreted over whole incremental decisions. Prove rejected actions, wrong player, invalid indices and post-terminal attempts preserve the entire state including RNG. Valid actions must not panic or diverge under proved reachable invariants.

Prove observe noninterference: states equal on a viewer's authorized information produce identical observations and action menus, regardless of opponent hand identities, library order or RNG. Include public mulligan declarations, own hand, public board/graveyards, actor-dependent menus, and terminal behavior. Do not confuse hiding struct fields with an information-flow proof.

Prove deterministic seeded/action replay and clone isolation for the actual Rust state representation: applying a branch cannot mutate the original or another branch. Game::clone is for internal search; it must not become a hidden-information policy API. No MCTS, RL trainer or UI undo feature in this task. Update registry, retain all existing checks/proofs and independent review.

## Delivery requirements

Read AGENTS.md, docs/formal-verification-plan.md, docs/rules-scope.md and proofs/README.md. Keep all proof claims scoped to the two existing decks, including mirrors. Actual production Rust must be extracted with the pinned Charon/Aeneas toolchain, and Lean must check the stated correspondence. No fake generated code, game-rule axioms, sorry/admit, or silently weakened acceptance. Tests supplement proofs.

Every candidate must pass ./scripts/verify and nv-symphony's fresh independent review before local automatic integration. Use pabloxrl for all commits. Maintain one workpad prefixed <!-- nv-symphony-workpad -->. Update the proof coverage registry and docs with exactly what is newly proved and remaining gaps. Read .nv-evidence/integration-feedback.json on resume. Do not edit the controller, queue or its policy to waive gates.

Predecessors must be integrated into main before this work is dispatched. If a tool limitation remains after concrete fixes/refactors, retain a minimized reproduction and precise evidence rather than marking the rule proved or asking a vague permission question.

## Dependency

Requires #7 integrated with verified evidence before dispatch.
