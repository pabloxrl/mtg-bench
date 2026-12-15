# Advanced combat implementation status (GH-33)

This branch is work in progress, not a verified release. The extracted runtime,
initialized game composition and predecessor proof consumers now compile for the
current six public deck constructors. Advanced fixture constructors, the combined
real-card interaction, live references and exact coverage/source bindings remain
unfinished. Full verification and independent review are still required.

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

## Checked refinement and composition

The genuine Charon/Aeneas extraction is checked against independent specifications
for the eligibility snapshot, early and normal participation, unordered allocation,
simultaneous event ledgers, lifelink, deathtouch deaths and survivor pruning.
`AdvancedResolve.resolve` checks the complete extracted damage-step implementation;
`AdvancedAdvance.advance` composes both required steps and intermediate state-based
actions. `AdvancedGameDomain`, `AdvancedFinishInvariant` and the allocation
invariants establish and preserve their domains from real game initialization.
The definition facts cover all 32 registry entries. The six public constructors
still do not contain the new advanced fixture cards.

`Composition` and `Ruleset.checked` retain initialized history, observation,
accepted-action, rejection-atomicity and diagnostic results. The life-clock bounds
account for up to 200 lifelink life per controller per damage step. The signed-life
projection includes simultaneous gain before each lethal check. The public
observation and hidden-information results include the new combat snapshot fields.

The complete allocation proofs construct legal actual API choices for both
blocker and player columns. Each step completes within 201 actions, both steps
within 402, and FinishBlocks plus completion within 403. A constructed canonical
plan establishes plan existence from initialized invariants. Targets may adapt to
surviving participants between steps.

Reverse batch soundness reconstructs targets from actual successful blocker/player
allocation traces. `AdvancedAllocationLegality.initialized` initializes and
preserves the positive-player-column lethal threshold through every API action,
including rejection. Finite target functions are constructed from matrices;
backward fitting proves that each reconstructed target was legal for the prior
partial allocation. `AllocationBatch` and `AllocationMatrix` retain separate
normal-step choices after early deaths and the exact initialized FinishBlocks
snapshot. Automatically resolved normal steps remain explicit in the shared
transition relation. No obsolete blocker ordering is assumed.

Mana observation equivalence, equal-payment futures, reverse simulation for wasted
mana, compact/expanded resource traces and priority projection compile against
these transitions. Attack and block batch regressions remain intact. A fresh audit
of all predecessor required theorem roots plus the new composition roots checks
258 roots with only `propext`, `Classical.choice` and `Quot.sound`:
`.nv-evidence/required-roots-axioms.log`. This kernel evidence does not substitute
for the unchanged full freshness, coverage, dependency and verification gates.

## Remaining acceptance work

- Implement and prove the narrow static graveyard grant needed for the real-card
  deathtouch/trample combination. Brawn grants trample while in its controller's
  graveyard when that player controls a Forest; Greater Basilisk supplies three
  power and deathtouch. Preserve the supported registry's fail-closed handling of
  every other Oracle instruction. These cards are not yet imported or supported.
- Promote and prove advanced forty-card constructors, with focused, complete-game,
  replay, rejection and information-boundary regressions.
- Extend and execute both pinned live Forge/XMage adapters; reconcile rule-revision
  differences and retain all predecessor reference coverage.
- Update exact coverage/dependency/axiom/source bindings using checked evidence.
- Integrate current main, run full verification and fresh independent review on a
  clean candidate, repair findings and deliver one verified PR for the separate
  integration controller. Do not merge from this issue worker.
