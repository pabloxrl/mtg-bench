# Add data-defined damage, draw, removal and temporary-effect spells

Implement reusable instant/sorcery instructions for damage, drawing, destruction
and temporary power/toughness or keyword changes; target filters, quantities,
conditions, choices, durations and source/controller bindings must be typed.
Demonstrate different real cards sharing the same instruction with different
parameters. Cover response ordering, target disappearance, countered-by-rules
resolution, end-of-turn expiration, damage versus destruction, and draw/deck-out.
Implement the continuous-effect ordering subset needed for these selected
spells explicitly; do not mutate immutable base definitions or approximate
unimplemented interactions. Expand 40-card spell/creature fixtures and their
proofs, replay/observation tests and real-engine comparisons.

## Required delivery

Read docs/forty-card-expansion-plan.md and AGENTS.md. All shared acceptance in
the plan applies to this task: actual Rust/Lean refinement, initialized and
preserved composition conditions, explicit supported registry boundaries,
40-card decks only, focused/complete-game/reference regressions, full
./scripts/verify, fresh independent review and isolated controller integration.
Preserve earlier work and acceptance gates. Missing code, proofs, adapters or
failed checks are actionable work, not an operator blocker. Commit as pabloxrl.
