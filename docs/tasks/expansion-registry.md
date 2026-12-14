# Load shared card definitions and preserve the verified teaching games

Replace the fixed 14-row assumptions with a single immutable validated registry
and definition/instance distinction. Use explicit card types (never toughness
as a land discriminator), five-color cost representation with explicit supported
symbols, optional characteristics, face/layout identity and versioned provenance.
Migrate the original catalog and deck constructors without changing gameplay.
Provide the real catalog-to-reviewed-definition-to-runtime-artifact path plus a
Rust loader. Shipped definitions are data, not Rust per-card implementations.
Add at least one real vanilla card via an external data fixture without changing
Rust dispatch; exercise it in a complete 40-card fixture and the required proofs.
Cover duplicate IDs, revision drift, unknown symbols/layouts/operations, malformed
costs/stats, missing definitions and hostile sizes with explicit rejection.
Preserve replay or explicitly migrate/version it. Establish the typed ability
representation for later extension, but do not claim unimplemented abilities.
Parameterize or otherwise justify the registry well-formedness proof boundary;
prove original and added fixture initialization/composition. Update bridge
fingerprints and proof mapping rather than disabling the existing catalog gate.

## Required delivery

Read docs/forty-card-expansion-plan.md and AGENTS.md. All shared acceptance in
the plan applies to this task: actual Rust/Lean refinement, initialized and
preserved composition conditions, explicit supported registry boundaries,
40-card decks only, focused/complete-game/reference regressions, full
./scripts/verify, fresh independent review and isolated controller integration.
Preserve earlier work and acceptance gates. Missing code, proofs, adapters or
failed checks are actionable work, not an operator blocker. Commit as pabloxrl.
