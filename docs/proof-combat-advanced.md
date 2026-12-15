# Advanced combat implementation status (GH-33)

This branch is work in progress, not a verified release. The previous whole-game
proofs have not yet been updated for the changed state and transitions. The
existing required proof and freshness gates remain mandatory and must fail until
that work is complete. New conditional refinements cover the extracted damage-step
implementation, but do not yet establish initialized or preserved whole-game
composition.

## Runtime changes

Shared immutable keyword data controls first strike, double strike, trample,
deathtouch and lifelink. The first damage step records eligibility independently
of how much damage a participant deals. Dead participants are removed before the
second step; surviving attackers keep their historical blocked status. Each step
collects damage and gains before applying deaths and checking lethal life.
Deathtouch requires positive damage. Lifelink counts actual damage, including
overkill on creatures, and is not triggered by generic loss of life. Simultaneous
player damage and lifelink use `max(0, life + gain - damage)`.

Allocation remains unordered. The player can allocate to any surviving blocker,
including overassigning; `AssignPlayer` becomes available for trample only when
all blockers have lethal damage assigned, including already marked damage and
deathtouch. The supported representation still allows each blocker to block only
one attacker. No prevention, indestructibility, keyword-changing effects or
additional-block abilities have been introduced. The first-step snapshot is
public, as are all combat participants.

The rules observation date remains 2026-12-13. The relevant official text is the
[November 6, 2026 Comprehensive Rules](https://media.wizards.com/2026/downloads/MagicCompRules%2020261106.pdf),
particularly 510.1–510.4, 702.2, 702.4, 702.7, 702.15, 702.19 and 704. No historical
damage assignment order has been reintroduced. Live reference adapters still
need separate damage-step allocations and an explicit rules-revision audit.

## Data and development fixtures

Ten newly fetched definitions retain Oracle IDs, gameplay hashes, printing IDs,
source URLs and observation timestamps. They are Youthful Knight, Tundra Wolves,
Fencing Ace, Ridgetop Raptor, Stampeding Rhino, Charging Monstrosaur, Sedge Scorpion,
Moss Viper, Daybreak Chaplain and Trained Caracal. This demonstrates at least two
real definitions per family without card-name dispatch in transitions. Imported
definitions do not establish playable composition or Standard deck legality.

Three internal test recipes each contain sixteen basic lands and twenty-four
creatures. White uses four each of Youthful Knight, Tundra Wolves, Fencing Ace,
Daybreak Chaplain, Trained Caracal and Serra Angel. Green uses eight each of Sedge
Scorpion, Moss Viper and Stampeding Rhino. Red uses twelve each of Ridgetop Raptor
and Charging Monstrosaur. They are intentionally absent from `Deck` and the CLI
selector until their actual constructors and compositions are proved.

The test harness runs the production transitions, all 81 ordered pairings of
these three recipes and six previous decks, with eight seeds each. It checks
completion, deterministic replay, rejection atomicity and deciding-player menus.
This is empirical testing; the test fixture initialization is not a refined game
constructor. Focused tests cover damage steps, death timing, blocked history,
multiple blockers, trample legality and lifelink offsetting lethal damage.
The deathtouch/trample combination currently has generic allocation-query
coverage only; a full runtime/reference interaction scenario remains required.

The actual GH-32 executable at `7be5edef343c1bef81c591095c4cd5fb213d4b0b`
produced `tests/fixtures/combat-basic-v2-replay.txt`. CLI smoke checks preserve
its full choice sequence, alongside the retained GH-31 and original recordings.
Historical registry fingerprints authorize only their original deck sets.

## Checked damage-step components

The genuinely regenerated extraction is checked against independent specifications
in `AdvancedBegin`, `AdvancedParticipation`, `AdvancedPending` and
`AdvancedTrample`: eligibility snapshots, participation, pending assignments and
unordered trample thresholds. The definition and keyword theorems now cover all
32 registry definitions; predecessor theorems retain their narrower statements.

`AdvancedLedger` and `AdvancedEvents` refine the runtime's shared damage ledger.
`AdvancedAccumulate` checks both extracted accumulation loops against an event
specification over the unchanged damage-step snapshot. `AdvancedDeaths`,
`AdvancedStateBased` and `AdvancedSurvivors` check marking, simultaneous deaths,
ordered graveyard updates, card conservation and survivor pruning, including
historically blocked attackers. `AdvancedResolve.resolve` checks the complete
extracted `Game.resolve_damage_step`, including life gains before saturated life
loss, both players' state-based actions and the resulting outcome. Its premises
include registry bounds, unique board IDs, finite combat allocations and numeric
safety. `AdvancedGameDomain` derives these premises from the initialized and
preserved game invariant; the step theorem alone is not a verified game claim.

`AdvancedBudget` establishes a tighter lifelink bound of 200 per controller per
damage step when aggregate allocations and the total blocker count satisfy the
stated bounds. `AdvancedPreservation` transports board identity, capacity and
life-growth facts across the checked damage step. `AdvancedMenus` checks the
actual damage-phase menu, including optional player allocation followed by all
blocker choices. This is separate from the coarse arithmetic safety bound used
inside the loop proof and is needed for two-step and whole-game composition.
`AdvancedClock` separates the turn's pre-combat, early-step and completed-combat
life allowances. `AdvancedNoncombat` proves that unlisted participants receive
no damage. `AdvancedStepDomain` derives the second resolution call's required
board, allocation, graveyard and numeric conditions from the first checked step
and pruning. `AdvancedAdvance.advance` checks the actual extracted two-step
orchestrator against an independent sequencing relation, including early lethal
termination and a return for normal-step allocation choices. It preserves the
phase-dependent life bound.

The shared state invariant now counts player-directed allocations, records
step eligibility in its pending-choice condition, and requires zero player
allocation before damage begins. Its auxiliary seat life bound is 40000; the
stronger `LifeClock` bounds actual life by the current turn and damage-step
allowance. `DeploymentInvariant.initialized` initializes that clock for the six
existing public forty-card constructors. Opening, deployment, attack and block
preservation have been rechecked against this strengthened invariant and the
32-definition catalog.

`AdvancedGameDomain` derives all safety premises for damage advancement from
that game invariant, including global blocker count and exclusion of lands.
Its checked initializer establishes the complete domain for the first step
from a preserved block-phase state. `AdvancedFinish.finish_blocks` refines the
actual extracted API action through initialization and the two-step sequencing
relation, preserving the life clock. `AdvancedFinishInvariant.finish_blocks_valid`
now preserves the entire initialized game invariant through every sequencing
outcome: pending first-step choices, normal resolution, lethal early termination,
pruning followed by pending normal choices, and immediate normal resolution.
`AdvancedCombatData` composes the checked per-step card, identity, life and
metadata properties across the intermediate states. `AdvancedEarly` establishes
surviving group references, uniqueness and positive life before normal damage.

`AdvancedConservation`, `AdvancedPostSeat` and `AdvancedEffectFacts` establish
card conservation, surviving identities, seat validity and active-controller
life monotonicity for each simultaneous step. `AdvancedPostGame.finish_effect`
preserves the game invariant when a complete step from a valid damage state
finishes combat. `AdvancedSurvivorRelations` transports nonparticipant exclusion
through pruning.

`AdvancedAllocationDomain`, `AdvancedAllocationState` and
`AdvancedAllocationInvariant` check allocation updates against the same initialized
invariant. `AdvancedAssignBlocker.assign` and `AdvancedAssignPlayer.assign` refine
the actual API actions, including legal-menu membership, exact counter increments,
the player-assignment lethal threshold, and every resulting damage-step path.
`AdvancedTransitionInvariant` composes those paths without assuming a fresh
invariant after an early step. `AdvancedFrame` preserves turn and library data
through both steps. Cleanup and discard preserve the life clock.

The updated `TurnCombat`, interface safety, observation and `Composition` modules
compile against these refinements. `Composition.initialized_history`,
`initialized_observation`, `initialized_api` and `initialized_information` now
include both allocation actions and the independent two-step effect relation.
Their constructors still range over the six existing public forty-card decks;
this does not yet establish constructor coverage for the three internal advanced
fixtures. The public-information relation includes the early-participant snapshot
and current damage-step flag, and trample choices depend only on public boards.
A fresh 40-root axiom audit including these composition roots reports only
`propext`, `Classical.choice` and `Quot.sound`.

The legacy `CombatDeaths.remove_checked` boundary has been generalized to the
actual deathtouch ledger and its initialized ID bounds. Remaining old allocation,
resource-equivalence and batch consumers still require migration. Full coverage,
source binding and verification remain incomplete.

All these modules are included in `scripts/check-engine`; no predecessor proof
or acceptance check has been removed. Remaining proof consumers and their
coverage/dependency bindings must pass before full verification can succeed.

## Allocation completion and legacy consumers

The shared target relation now includes blocker and player columns. Checked
completion constructs legal extracted API actions, preserves target bounds, and
uses a strictly increasing assigned-damage measure. A damage step completes
within 201 actions; both steps complete within 402, and FinishBlocks plus both
steps within 403. Targets may adapt to survivors between steps. A constructed
canonical plan proves existence from initialized invariants, without assuming
plan existence or an extra damage-domain premise.

The legacy allocation entry points and ReachableDecisions use these generalized
results. Catalog, diagnostics, conservation, post-seat validity, resource counts,
resource histories, allocation substeps and deathtouch-aware board projection
compile. A fresh 64-root audit, including actual initialized histories and these
completion roots, reports only propext, Classical.choice and Quot.sound. This is
partial kernel evidence; remaining resource-equivalence and batch consumers,
registry bindings, advanced constructors and live references remain unfinished.

## Mana observations and simultaneous life

The full mana-equivalence and mana-budget ordering relations preserve the early
snapshot and damage-step flag. Their menus include player allocations and lethal
trample checks. Resolution relates the complete event ledger, both credited life
totals and deathtouch-aware deaths; survivor pruning and all five advance paths
preserve the relations. Initialized equivalent-payment futures and the reverse
simulation for wasted mana compile against the extracted advanced combat API.

The signed-life theorem now credits lifelink before each step's lethal check and
composes checks across early and normal damage. DecisionTrace uses initialized
strike snapshots and the 403-action completion result. A fresh 79-root audit,
including these initialized roots, reports only the three standard logical
axioms. Attack and block batch regressions also compile. Allocation matrix/batch
reconstruction and exact coverage bindings remain unfinished; this is not full
verification or advanced-deck constructor coverage.

## Remaining acceptance work

- Extend independent state/menu/effect specifications, constructor and preserved
  invariants, observations, complete-allocation arguments and game composition.
  Include first-step snapshots, per-step surviving participants, player damage,
  deathtouch deaths and life-growth/resource bounds in the checked domain.
- Connect all new runtime functions to required theorem coverage, dependency and
  axiom audits. Regenerate and bind exact sources only after the proofs pass.
- Promote forty-card fixtures through proved constructors; exercise combined
  keywords in actual runtime and reference scenarios, including zero damage.
- Extend both live reference adapters and their scenarios; run the pinned engines
  and reconcile revision differences. No old receipt covers this new behavior.
- Run full verification and fresh independent review on a clean committed
  candidate, then deliver a verified PR to the separate integration controller.
