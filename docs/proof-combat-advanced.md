# Advanced combat implementation status (GH-33)

This branch is work in progress, not a verified release. The previous whole-game
proofs have not yet been updated for the changed state and transitions. The
existing required proof and freshness gates remain mandatory and must fail until
that work is complete. `AdvancedKeywords.lean` establishes primitive refinements;
it does not establish initialized or preserved whole-game composition.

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
