# Expand shared card semantics through forty-card decks

## Authorization and boundary

Implement roadmap stages 1–4: shared database-backed card definitions, combat
mechanics, interactive spells, and reusable activated/triggered abilities.
Keep every shipped deck exactly 40 cards. Preserve the original green/white
teaching decks as regressions; add five expanded mono-color teaching decks,
one per color, selected for reusable mechanics and meaningful decisions.
These are custom teaching decks, not Standard-legal constructed decks or full
Standard support. Prefer cards from a pinned, dated paper-Standard catalog
where their mechanics fit, but never confuse card legality with deck legality.
Record actual source identities, Oracle revisions, rules date and selection.
No 60-card expansion, sideboarding, match tournaments, policy training/search,
GUI, images, draft or sealed construction in this milestone.

The final stage is a substantial independent-engine comparison campaign against
both real pinned Forge and XMage, covering the whole supported expanded pool.

## Architecture

Maintain a source catalog (all imported data), one executable CardDefinition
schema (validated supported data) and per-game CardInstance state. Definitions
have explicit types, costs, layout/faces, characteristics, identity/revision and
typed ability programs; instances reference immutable definitions and carry
object identity, ownership/control, zones, counters and other dynamic state.
Compute effective characteristics through shared rules. Handle zone-change
identity and last-known information explicitly where the pool needs them.

Import curated executable definitions tied to catalog records into a portable
versioned registry artifact; load/validate it with the Rust play path. An actual
new definition using supported mechanics must load without adding a Rust
card-name match, enum variant or card-specific implementation. Keep database,
network, model and Oracle-prose interpretation outside game transitions. The
existing DuckDB/Parquet catalog remains the source/research interface, not a
per-action runtime dependency. A reviewed executable overlay supplies semantics
that catalog text alone cannot supply. Normal play must not need Python, Java,
a database server or proof tooling. Provide the shipped registry locally.

Use a typed, deliberately bounded ability representation and shared Rust
semantics; do not introduce arbitrary per-card Rust/script escape hatches.
Reject unsupported layouts, costs, instructions and compositions at ingestion
or deck validation. Preserve raw catalog fields losslessly even when not
executable. Unknown data never defaults to vanilla/zero-cost behavior. Version
registry, semantics and replay identity together. Extend representations only
as needed for this pool, with explicit boundaries instead of universal claims.

## Sequence

1. Shared definitions, loader and registry; migrate the existing cards/proofs.
2. Flying/reach, vigilance and haste with data-defined examples.
3. First/double strike, trample, deathtouch and lifelink with interaction proofs.
4. Actual priority, stack, mana/cost choices, targeting and state-based actions.
5. Reusable instant/sorcery effects: damage, draw, destruction, temporary changes.
6. Activated abilities: costs, timing, mana/non-mana distinction and resolution.
7. Triggered abilities, tokens, counters and selected static/continuous or
   replacement effects; explicit event ordering and zone semantics.
8. Five expanded 40-card decks, complete pool/composition proofs and accessible
   CLI/registry/deck documentation; retain both original decks.
9. Strong whole-pool three-engine differential campaign and discrepancy audit.

Each step has a task in docs/tasks/expansion-*.md. Dependencies are controller
owned in symphony-queue.json. Workers may choose exact real cards and small
internal substeps, resolving missing mechanics within these stages without
routine approval. Do not silently drop requested mechanic families to finish.
Select simple cards with a complete supportable dependency closure; avoid
pulling unrelated mechanics into scope merely to support a particular card.

## Acceptance shared by every stage

- Implement actual Rust behavior, Lean specifications and genuine pinned
  Charon/Aeneas refinement. Preserve old proofs while updating any changed
  abstraction, initialization, invariant, observation or composition boundary.
  Shared primitive proofs alone do not prove arbitrary programs/decks. Tie
  supported registry revisions and deck constructors to checked conditions.
  Validate the loader/compiler boundary and disclose any remaining trust;
  malformed registry programs must not reach supposedly proved transitions.
- Update required rule-to-theorem coverage and dependency audits. No sorry,
  admitted game-rule axioms, shadow-only interpreter or weakened required rows.
  Do not continue using finite-depletion/progress/capacity arguments after new
  effects invalidate them. Handle loops/draws and resource bounds explicitly;
  truncation/resource failure is not a successful completed game.
- Add focused mechanic and interaction tests, legal/illegal choices, rejection
  atomicity, player-information boundaries, deterministic replay and complete
  games. Preserve old regressions; extend actual reference adapters/scenarios
  alongside mechanics. No test-double rules count as reference evidence.
- Run full ./scripts/verify, including actual reference-validation, for the
  exact candidate, then fresh independent review and isolated integration.
  Local checks remain authoritative; no CI-only or evidence-only substitute.
- Keep capabilities, imported catalog, proved scope and dated legality distinct.
  Expose only fully supported/proved compositions as playable. Intermediate
  stages may ship smaller complete fixtures/decks, never a partial mechanic
  advertised as complete. Provide at least two distinct real card definitions
  for each reusable effect family where applicable to demonstrate parameter
  reuse; a single keyword on multiple cards need not duplicate engine code.
- Preserve the original deck lists and recognizable command paths. With a
  versioned protocol change, retain old replay support or supply an explicit
  migration and compatibility regression; never silently reinterpret a replay.
- Keep work moving through failures and missing proofs. Only real missing user
  information, authentication/access or permission needs an operator pause.
  Do not alter acceptance, readiness policy or controller integration gates.

## Final expansion target

Ship five additional distinct 40-card mono-color teaching decks (white, blue,
black, red, green) with at least five distinct nonbasic card identities per new
deck. They may share cards with each other or the originals where appropriate,
but the expanded pool must exercise every implemented mechanic family and
show data reuse. Basic-land counts and individual lists are implementation
choices; document strategy and avoid claiming competitive balance. Retain the
original two decks: seven supported decks total. Report unique supported
cards, instructions/mechanics, proof obligations and interaction coverage.
The final reference task covers all 49 ordered deck pairings including mirrors.

## Tracked queue

- #31: Load shared card definitions and preserve the verified teaching games (`docs/tasks/expansion-registry.md`).
- #32: Expand combat with flying, reach, vigilance and haste (`docs/tasks/expansion-combat-basic.md`).
- #33: Prove first strike, double strike, trample, deathtouch and lifelink (`docs/tasks/expansion-combat-advanced.md`).
- #34: Introduce explicit priority, stack, targets and payment semantics (`docs/tasks/expansion-stack.md`).
- #35: Add data-defined damage, draw, removal and temporary-effect spells (`docs/tasks/expansion-spells.md`).
- #36: Add reusable activated abilities and their costs (`docs/tasks/expansion-activated.md`).
- #37: Add triggers, tokens, counters and required shared effect semantics (`docs/tasks/expansion-triggered.md`).
- #38: Ship five expanded forty-card decks with complete verified compositions (`docs/tasks/expansion-decks.md`).
- #39: Audit the expanded pool against Forge and XMage across all deck pairings (`docs/tasks/expansion-reference-audit.md`).
