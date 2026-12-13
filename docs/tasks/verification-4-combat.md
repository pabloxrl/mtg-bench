# Prove attack, block, allocation and simultaneous combat resolution

## Acceptance

Prove every optional legal attack set is expressible by Attack/FinishAttacks and only eligible untapped nonsick creatures attack once and tap. Prove blocker eligibility (sickness permitted), one attacker per blocker, multiple blockers, optional no blocks and complete incremental assignment.

Prove pending_damage/Assign express every legal full allocation and only legal allocations: all attacker power accounted for, overassignment allowed, no obsolete blocker-order or lethal-first rule. Prove FinishBlocks/advance_damage uses a pre-resolution snapshot: unblocked damage to player, blocked attackers never hit player even if blockers disappear, each blocker full power to its attacker, all marked damage before simultaneous deaths, correct graveyard/survivor multisets and life/outcome. Prove damage bounds and all indices/reference lookups safe. No replacement of whole-resolution proof with merely the existing lethal predicate. Update registry and preserve full local checks/performance evidence.

## Delivery requirements

Read AGENTS.md, docs/formal-verification-plan.md, docs/rules-scope.md and proofs/README.md. Keep all proof claims scoped to the two existing decks, including mirrors. Actual production Rust must be extracted with the pinned Charon/Aeneas toolchain, and Lean must check the stated correspondence. No fake generated code, game-rule axioms, sorry/admit, or silently weakened acceptance. Tests supplement proofs.

Every candidate must pass ./scripts/verify and nv-symphony's fresh independent review before local automatic integration. Use pabloxrl for all commits. Maintain one workpad prefixed <!-- nv-symphony-workpad -->. Update the proof coverage registry and docs with exactly what is newly proved and remaining gaps. Read .nv-evidence/integration-feedback.json on resume. Do not edit the controller, queue or its policy to waive gates.

Predecessors must be integrated into main before this work is dispatched. If a tool limitation remains after concrete fixes/refactors, retain a minimized reproduction and precise evidence rather than marking the rule proved or asking a vague permission question.

## Dependency

Requires #5 integrated with verified evidence before dispatch.
