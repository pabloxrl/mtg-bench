# Add reusable activated abilities and their costs

Implement activated abilities as definition data with typed costs, activation
restrictions, targets and effects using shared operations. Include real tap-for-
mana abilities and non-mana activations with tap/mana costs; add sacrifice costs
only with complete selected-card semantics. Cover sickness for creature tap
costs, ability/source independence, cost payment versus effects, priority and
responses, insufficient resources, illegal targets and rejection atomicity.
Resolve mana abilities correctly without treating every activation as a spell.
Use multiple real definitions to demonstrate reuse, and complete 40-card
fixtures with actual Charon/Aeneas proofs and live reference-engine scenarios.
Keep unsupported cost/forms rejected rather than unconstrained callbacks.

## Required delivery

Read docs/forty-card-expansion-plan.md and AGENTS.md. All shared acceptance in
the plan applies to this task: actual Rust/Lean refinement, initialized and
preserved composition conditions, explicit supported registry boundaries,
40-card decks only, focused/complete-game/reference regressions, full
./scripts/verify, fresh independent review and isolated controller integration.
Preserve earlier work and acceptance gates. Missing code, proofs, adapters or
failed checks are actionable work, not an operator blocker. Commit as pabloxrl.
