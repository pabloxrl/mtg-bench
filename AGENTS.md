# Working on mtg-bench

See [CONTRIBUTING.md](CONTRIBUTING.md) for check commands and
[the architecture guide](docs/architecture.md) for source entry points and boundaries.

Build a small, understandable Magic: The Gathering research engine. Read the assigned issue and its milestone plan: docs/formal-verification-plan.md for rules proofs, docs/card-data-plan.md for the subsequent research-data work.

- Use Rust for the engine. Keep the deterministic rules core independent of terminal I/O, policies, clocks, networking, and logging. Use safe Rust; measure performance rather than promising it.
- Cargo is the friendly local entry point; Bazel is the monorepo build graph. Both must build and test the same sources. Pin tools and dependencies. Keep future simulation/training adapters outside the rules core.
- Prefer plain language, helpful errors, named cards, short runnable examples, and a README a curious human can enjoy. Distinguish implemented features from plans.
- Maintain a precise rules scope and tests for edge cases. Unsupported cards must be rejected explicitly. Never silently approximate a supported rule.
- Lean specifications and verified Rust are different claims. Only call Rust verified when extraction from the current source and its refinement proofs actually pass. No sorry, admitted axioms, or invented generated code.
- Every commit must use name pabloxrl and email 3399745+pabloxrl@users.noreply.github.com. Configure this locally in each checkout. Never use a corporate identity.
- Use nv-symphony issue branches and its verification and independent review helpers. Workers may push and create PRs. Local checks, not CI, gate integration. The repository integration controller may merge a reviewed exact candidate after rerunning local checks; workers do not bypass the controller.
- Run ./scripts/verify. Record actual commands/results, performance measurement conditions, and remaining proof coverage. Preserve existing work. Do not weaken tests to get a pass.
- Do not copy personal vault content, local account information, secrets, or internal infrastructure into this public repo.

On resume, read `.nv-evidence/integration-feedback.json` if present. A stale delivery is automatically returned to readiness: integrate the current main, fix the reported failure, and rerun verification and independent review before delivering again.

Issues 3–9 cover formal verification of all rules necessary for the two existing teaching decks (including mirrors). Do not add new cards/mechanics or training/UI features during that milestone. Each stage must connect actual runtime Rust to a Lean specification through genuine extraction, preserve existing proofs and update the rule-to-theorem coverage registry. Preconditions must be initialized and preserved; unproved reachable branches, game-rule axioms, sorry/admit or a proof-only shadow engine cannot satisfy acceptance. Read the assigned stage in docs/tasks and its predecessor evidence. The sequential queue is controller-owned; workers must not edit it or its acceptance gates.

After verified integration of issue 9, the next milestone is docs/card-data-plan.md: versioned snapshots, a Parquet/DuckDB research catalog, features, local embeddings and an explicit bridge to the existing supported cards. Research catalog growth never implies playable support or proof coverage. Preserve all established engine proofs. Python research tooling is allowed with pinned dependencies; runtime gameplay remains Rust. Do not add Standard mechanics, policy training, search algorithms or a graphical game UI under the data milestone.

## Keep unfinished work moving

Missing code, missing lemmas/proofs, extraction limitations that can be refactored, failed tests and review findings are implementation tasks. Add the necessary work to the issue's checklist, implement it, and keep iterating. Do not remove readiness or declare an operator blocker merely because the completion gate correctly identifies unfinished work. A gate blocks merging; it does not block continued implementation. This project instruction takes precedence over generic delivery guidance to remove readiness after recording a blocker.

Only genuinely missing user information, authentication/access or a permission that needs the operator may pause execution. Use `needs-operator` only for such a concrete external requirement, with the exact missing action and attempted remedies in the workpad. Do not use it for difficult proofs, a large scope, a failed check or a missing implementation. Preserve all acceptance and proof gates. Ordinary missing prerequisites within the approved milestone are authorized implementation work; resolve them without routine confirmation.

## Expanding cards and decks

Before adding a playable card or deck, inventory its mechanics and interactions against current support and proof coverage. Missing rules are implementation work: extend the actual Rust rules, Lean specifications and genuine Charon/Aeneas refinement proofs, including initialization, preserved invariants, observations and whole-game composition as affected. Update the coverage registry and fail closed on unsupported cards or incomplete required proofs. Existing two-deck proofs do not automatically cover new cards, deck constructors or compositions. Research catalog presence and format legality do not establish playable or verified support.

Extend tests alongside every new deck: focused card/mechanic and interaction regressions, deck construction and rejection checks, seeded complete games against the supported decks and mirrors, deterministic replay, rejection atomicity and player-information boundaries. Use a documented coverage strategy if the pairing space becomes large; distinguish test coverage from formal proof. Preserve previous deck regressions. Run full local verification and fresh independent review before integration, and expose new decks as supported only when their required rules and proofs pass. This is a standing expansion requirement, not authorization to expand a milestone whose scope is onboarding or research only.

## Authorized forty-card expansion

The active follow-on milestone is docs/forty-card-expansion-plan.md and its
docs/tasks/expansion-*.md tasks: shared database-loaded definitions, combat
mechanics, stack/spells, activated/triggered abilities, five additional 40-card
decks and a strong Forge/XMage differential audit. The original two decks
remain regressions. Read the assigned task and the common acceptance. Historical
no-new-mechanics restrictions above applied to the completed proof/data/onboarding
milestones, not this explicitly authorized expansion. Keep gameplay in Rust,
reuse typed ability semantics, and prove new definitions/compositions through
actual extraction. No 60-card Standard decks, training/search, GUI or images.

## Bounded issue assistance

After recording acceptance, continue working. Before integrating changes and
before delivery, check .nv-evidence/parallel-review.md if present. Follow the
snapshot and review instructions in scripts/proof_team/README.md. Only the
issue owner integrates. Never wait for helpers or run a second dispatch.
Keep ordinary verification, independent review and controller gates intact.

## Persistent proof team

Use the successive rounds protocol in scripts/proof_team/README.md. Queue
independent pairs in .nv-evidence/proof-requests/ as new proof obligations
emerge. Check proof-result-*.md at each milestone. Record which drafts were
adopted or rejected. Continue independent work while the scheduler runs.

For implementation pairs, use the compiled proof request format in
scripts/proof_team/README.md. Supply exact statements and stable imports.
The two private Lean workers return checked modules to .nv-evidence only.
Review and integrate useful ones and keep the normal release gates intact.
