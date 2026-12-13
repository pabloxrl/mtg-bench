# Compose and audit full formal verification of the two-deck ruleset

## Acceptance

Prove the final initialization-plus-step refinement theorem over all reachable histories and the observation correspondence theorem, using earlier extracted-code results. Prove all preconditions originate in initialization and are preserved; never assume the desired invariant per move. Cover every action and phase variant, all deck pairings and all required registry entries, with arithmetic/index safety and computation termination accounted for.

Audit transitive axioms/trusted dependencies, reachable opaque/external game functions, excluded source, generated-code provenance and registry completeness. Prove the abstraction equivalences for collapsed mana/priority/substeps and nonnegative terminal life, or explicitly leave the milestone incomplete until gaps are resolved. Standard Lean foundations and explicitly reviewed upstream library models are declared trust, not homemade game axioms. No sorry/admit or proof-only shadow implementation.

Make scripts/verify regenerate actual source extractions, check every theorem in the registry and fail if coverage regresses or a required rule is unproved. Demonstrate meaningful negative checks (stale extraction, removed obligation/theorem, deliberate local behavioral change) in disposable copies. Preserve CLI examples and baseline performance report. Only after successful full verification and fresh independent audit may README say formally verified for this supported two-deck ruleset, with trust boundary and API restrictions adjacent. Do not claim all Magic, perfect randomness, compiler correctness or formal GUI correctness.

## Delivery requirements

Read AGENTS.md, docs/formal-verification-plan.md, docs/rules-scope.md and proofs/README.md. Keep all proof claims scoped to the two existing decks, including mirrors. Actual production Rust must be extracted with the pinned Charon/Aeneas toolchain, and Lean must check the stated correspondence. No fake generated code, game-rule axioms, sorry/admit, or silently weakened acceptance. Tests supplement proofs.

Every candidate must pass ./scripts/verify and nv-symphony's fresh independent review before local automatic integration. Use pabloxrl for all commits. Maintain one workpad prefixed <!-- nv-symphony-workpad -->. Update the proof coverage registry and docs with exactly what is newly proved and remaining gaps. Read .nv-evidence/integration-feedback.json on resume. Do not edit the controller, queue or its policy to waive gates.

Predecessors must be integrated into main before this work is dispatched. If a tool limitation remains after concrete fixes/refactors, retain a minimized reproduction and precise evidence rather than marking the rule proved or asking a vague permission question.

## Dependency

Requires #8 integrated with verified evidence before dispatch.
