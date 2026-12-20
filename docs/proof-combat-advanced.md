# Advanced combat refinement (GH-33)

GH-34 migration status: the whole-engine composition claims below describe the
previously integrated GH-9/GH-33 model. They are not a current full-refinement
claim for the explicit-stack source. The migrated combat completion components
now check actual priority passes, with bounds of 408 actions from a damage
allocation decision and 411 from FinishBlocks. Their closed-decision/protocol
conditions must still be initialized and preserved by the revised global
composition; full verification and independent review remain required.

The supported domain has 34 approved definitions and nine fixed forty-card
constructors, including all 81 ordered pairings. Actual Rust extraction, checked
Lean refinements and initialized/preserved composition cover all five advanced
combat families. This does not prove arbitrary loaded registries or other decks.
Exact candidate verification and independent review are recorded in the
[issue workpad](https://github.com/pabloxrl/mtg-bench/issues/33#issuecomment-7717529588).

## Shared runtime semantics

Immutable typed keyword data controls first strike, double strike, trample,
deathtouch and lifelink. The first damage step records eligibility independently
of how much damage a participant deals. Dead participants are removed before the
second step; surviving attackers keep their historical blocked status. Each step
collects damage and gains before applying deaths and checking lethal life.
Deathtouch requires positive damage. Lifelink counts actual damage, including
overkill on creatures, and is not triggered by generic loss of life. Simultaneous
player damage and lifelink use `max(0, life + gain - damage)`.

Allocation is unordered. The player can allocate to any surviving blocker,
including overassigning; `AssignPlayer` becomes available for trample only when
all blockers have lethal damage assigned, including already marked damage and
deathtouch. Each blocker can block only one attacker. Brawn's typed static program
grants trample to its controller's creatures while it is in that player's graveyard
and that player controls a Forest. It is re-evaluated in each damage step, including
when Brawn dies during early damage. The compiler rejects modified conditions and
basic-land subtype/color mismatches. Transitions query typed abilities, not names.

Prevention, indestructibility, other keyword-changing effects, control changes,
additional-block abilities and response spells remain unsupported. The early
snapshot and all combat participants are public. The CLI identifies early/normal
damage and shows damage assigned to the defending player.

The registry observation date is 2026-12-13. The rules contract remains the
[November 6, 2026 Comprehensive Rules](https://media.wizards.com/2026/downloads/MagicCompRules%2020261106.pdf),
particularly 510.1–510.4, 702.2, 702.4, 702.7, 702.15, 702.19 and 704. No historical
damage assignment order is imposed.

## Definitions and forty-card fixtures

Twelve source-backed additions retain Oracle IDs, gameplay hashes, printing IDs,
source URLs and observation timestamps. Youthful Knight and Tundra Wolves supply
first strike; Fencing Ace and Ridgetop Raptor supply double strike; Stampeding Rhino
and Charging Monstrosaur supply trample; Sedge Scorpion and Moss Viper supply
deathtouch; Daybreak Chaplain and Trained Caracal supply lifelink. Brawn and Greater
Basilisk provide the real deathtouch/trample interaction. Catalog membership and
format legality remain distinct from this supported composition boundary.

Each fixture has sixteen basic lands and twenty-four creatures:

| Constructor | Creatures |
| --- | --- |
| `strike` | Four each Youthful Knight, Tundra Wolves, Fencing Ace, Daybreak Chaplain, Trained Caracal, Serra Angel |
| `venom` | Four each Sedge Scorpion, Moss Viper, Stampeding Rhino, Brawn, Greater Basilisk, Giant Spider |
| `raptor` | Twelve each Ridgetop Raptor and Charging Monstrosaur |

All six predecessor recipes remain unchanged. Production-constructor regressions
exercise all 81 ordered pairings with eight seeds each (648 complete-game cases),
including deterministic replay, rejection atomicity and deciding-player menus.
Focused regressions cover participation, simultaneous deaths, blocked history,
multiple blockers, trample legality, deathtouch/trample and lifelink offsetting
lethal damage. The between-step grant test uses cards from venom/strike: Brawn dies
in the early step and Greater Basilisk assigns trample damage in the normal step.

The actual GH-32 executable at `7be5edef343c1bef81c591095c4cd5fb213d4b0b`
produced `tests/fixtures/combat-basic-v2-replay.txt`. CLI smoke checks preserve
its full choice sequence, alongside the retained GH-31 and original recordings.
Historical registry fingerprints authorize only their original deck sets.
Advanced picker, complete human/demo replay and two-step display regressions are
part of the same CLI gate.

## Extracted refinement and composition

Genuine Charon/Aeneas extraction is checked against independent specifications
for the eligibility snapshot, early/normal participation, unordered allocation,
simultaneous event ledgers, lifelink, deathtouch deaths and survivor pruning.
`AdvancedGrant` relates the typed static program to the independent graveyard and
Forest predicate. `AdvancedResolve.resolve` checks the complete extracted damage
step; `AdvancedAdvance.advance` composes both required steps and intermediate
state-based actions. `AdvancedGameDomain`, `AdvancedFinishInvariant` and allocation
invariants establish and preserve their domains from real game initialization.

`Composition` and `Ruleset.checked` retain initialized history, observation,
accepted-action, rejection-atomicity and diagnostic results for all nine constructors.
The life clock permits up to 200 lifelink life per controller per damage step and
400 per turn, within the preserved library-derived game bound. Signed life includes
simultaneous gain before each lethal check. Public-information and mana-equivalence
proofs transport the public graveyard/Forest condition and early snapshot.

Allocation proofs construct actual legal API choices for blocker and player
columns. Each step completes within 201 actions, both steps and explicit priority passes within 408, and
FinishBlocks plus completion within 411. A constructed canonical plan establishes
existence from initialized invariants. Normal-step targets use actual survivors.
Reverse batch soundness reconstructs targets from actual successful assignments;
`AdvancedAllocationLegality.initialized` initializes and preserves the positive
player-column lethal requirement through every API action, including rejection.
`AllocationBatch` and `AllocationMatrix` retain separate normal-step choices after
early deaths and the exact initialized FinishBlocks snapshot.

Mana observation equivalence, equal-payment futures, reverse simulation for wasted
mana, compact/expanded resource traces, priority projection and attack/block batches
remain checked. The coverage registry contains 147 extracted Rust symbol groups,
12 complete required rule rows and 223 refinement claims. Kernel inspection checks
32 initialized dependency roots without traversing generated implementation or
specification bodies. The axiom/type audit covers 458 declarations and permits
only `propext`, `Classical.choice` and `Quot.sound`. All 136 project functions in
LLBC have translated bodies. Source freshness is checked before and after genuine
re-extraction; generated Lean and LLBC are never hand-edited.

Named extracted data constants keep table elaboration manageable.
`Catalog.definition_data` binds every constant to the executable table;
`Catalog.definition_count` binds the safe-query guard to its exact extent.
`RegistryData` supplies data simplification and materializes Lean's generated
phase-discriminator equations once for shared imports; it assumes no rule equation.
The loader/compiler remain tested ingestion outside the universal proof boundary.

## Live reference evidence and delivery gates

Both pinned Forge and XMage execute the 48-scenario suite, preserving all 23
predecessor cases. Advanced pairings and extra fixed seeds exercise both damage
steps, surviving choices, removed blockers, deathtouch/trample through multiple
blockers and lifelink. The first campaign sampled 9,122 checkpoints. Every sampled
preterminal state and all winners/reasons/life totals agree. The passive scenario
matches completely; 47 combat cases retain explicit terminal combat/death/graveyard
discrepancies. These are disclosed divergences, not matching games.

Full live validation reproduced both complete repetitions, detected its deliberate
Forge first-checkpoint mutation, and reproduced the passive match after restoration.
`references/receipts.json` retains the discrepancies. The
[reference audit](../references/README.md#advanced-combat-campaign-gh-33) documents
native per-step callbacks, post-2024 damage-order settings, Brawn self-reference
wording and the retained CR 104.1/704.3 terminal boundary.

Every delivered revision must pass full `./scripts/verify` through the required
worker helper, fresh independent review and separate controller integration.
Earlier kernel or reference evidence does not substitute for exact-candidate gates.
The issue worker delivers a verified PR and does not merge it.

## Runtime measurement

`cargo run --release -p mtg-cli --locked -- bench 1000 0 strike venom` completed
1,000 games (seeds 0–999), 129,585 actions and zero truncations. The timed loop was
0.072874 seconds (13,722 games/second); compilation is excluded. This was one Darwin
arm64 run with pinned Rust 1.98.1 while Lean checks were also running, not an isolated
benchmark or a performance guarantee.
