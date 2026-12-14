# Expand combat with flying, reach, vigilance and haste

Implement flying/reach legality, vigilance tapping behavior and haste attack/
tap eligibility as shared mechanics referenced by card data. Select real cards
for all four mechanics and exercise combinations, lost/gained eligibility where
supported, sickness, control history and illegal blocks/attacks. Do not model
haste as removal of every timing restriction. Add complete 40-card fixture
decks and actual three-engine scenarios; preserve original deck behavior.
Prove applicable legality, transition, observation and combat invariants plus
the new definitions/deck compositions. Make runtime support and proof coverage
specific to the actually supported ability forms.

## Required delivery

Read docs/forty-card-expansion-plan.md and AGENTS.md. All shared acceptance in
the plan applies to this task: actual Rust/Lean refinement, initialized and
preserved composition conditions, explicit supported registry boundaries,
40-card decks only, focused/complete-game/reference regressions, full
./scripts/verify, fresh independent review and isolated controller integration.
Preserve earlier work and acceptance gates. Missing code, proofs, adapters or
failed checks are actionable work, not an operator blocker. Commit as pabloxrl.
