# Prove first strike, double strike, trample, deathtouch and lifelink

Implement all five families as shared data-driven combat semantics. Explicitly
model required damage steps, surviving participants and appropriate state-based
actions between steps. Cover first/double-strike participation, simultaneous
damage/deaths, lethal allocation, multiple blockers, deathtouch plus trample,
lifelink with lethal and life loss, and blocked attackers after blocker removal
where that interaction is reachable. Distinguish damage from loss of life.
Use the pinned rules date rather than reproducing obsolete damage-order rules.
Add real-card 40-card fixtures, complete games and live Forge/XMage coverage;
reconcile rules-revision differences explicitly. Extend actual extracted proofs
and game composition, not just individual arithmetic lemmas.

## Required delivery

Read docs/forty-card-expansion-plan.md and AGENTS.md. All shared acceptance in
the plan applies to this task: actual Rust/Lean refinement, initialized and
preserved composition conditions, explicit supported registry boundaries,
40-card decks only, focused/complete-game/reference regressions, full
./scripts/verify, fresh independent review and isolated controller integration.
Preserve earlier work and acceptance gates. Missing code, proofs, adapters or
failed checks are actionable work, not an operator blocker. Commit as pabloxrl.
