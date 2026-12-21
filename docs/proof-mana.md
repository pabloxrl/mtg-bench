# Mana and deployment correspondence (GH-5)

GH-35 extends source comparison to the mixed-color internal spell fixture.
`ManaView.Same` retains equal available-source counts for each immutable color,
and `ManaOrder.State` retains the corresponding per-color inequalities.
Activation correspondence selects an actual offered source of the same color;
an Island and a Mountain are not interchangeable. The initialized monochrome
corollaries retain the original universal source-choice guarantee for the
teaching decks. Ordered draws, creature destruction, temporary characteristics
and effective state-based removal preserve these relations through their actual
program effects. The full build, audits and independent review bind release evidence to the
exact committed candidate.

> This is the historical stage proof map. References to later obligations or
> incomplete broad rows describe that stage; [GH-9 composition](proof-composition.md)
> now supplies the initialized whole-rules proofs and current release boundary.

These proofs check the existing production Rust through the pinned Charon/Aeneas
extraction. No Rust or generated implementation changed. The scope remains the
two 40-card teaching decks, all four ordered pairings, including mirrors.

## Payment

`Mana.payment_checked` connects `Game.payment` to a mathematical specification:
filter board positions for matching untapped basic lands, take the colored cost,
then take the generic cost from the remaining untapped basic lands. Card costs
come from the closed catalog whose identity and numeric facts are checked by
`Foundation.catalog_refines` and `Foundation.catalog_identity_refines`.

The result is total for supported cards and deck-bounded boards. Success is
**equivalent** to having enough matching lands and enough total untapped lands.
A successful result has distinct in-range positions, exactly the total cost,
only untapped basic lands, and at least the required matching-color count.
Both loops have decreasing termination measures; scalar casts, additions,
indexing and pushes are checked. Insufficient color and insufficient total
produce `none`, not a successful-execution assumption.

`Deployment.activate_mana_refines` checks explicit mana activation: the selected
source taps, its mana kind is credited to the pool, and the pass marker clears.
The stack, priority holder, unselected permanents, IDs, cards, marked damage,
sickness, life and other zones are unchanged. Mana activation is immediate.

`InteractionPaymentOrder.payments_order` proves the exact ordered payment list
from actual pool enumeration, including colored-cost rejection and the completion
filter. It complements payment soundness/completeness and preserves the ordering
needed by deterministic legal-action consumers.

`ManaChoices.payment_choice_refines` relates the actual fixed selection to any
explicit distinct eligible payment of the exact total. On a monocolored board,
all such choices leave the same affordability for every later card of that
color. `DeploymentInvariant.monocolor` derives this restriction from deck
multiset conservation and the explicit monochrome constructor classification.
This historical restriction does not apply to the mixed-color spell fixture. The tap frame
also preserves every creature and every non-tap permanent field. Basic-land
identity does not affect a supported rule; this equivalence is about future
mana resources, not equality of the displayed tapped land IDs. Tapping solely
to waste unused floating mana remains excluded as stated in `rules-scope.md`.

## Public actions and rejection

`DeploymentMenus.main_menu` checks the exact hand-order menu for **both** main
phases. `play_mem` and `cast_mem` characterize membership by index, card type,
land allowance and affordability. The existing universal `OpeningAPI.wrong_player`
and `game_over` lemmas continue to cover the public API prechecks.

`DeploymentAPI.play_land` and `cast_creature` connect the exported `Game.apply`
to `Effect`, including:

- exact ordered hand removal and one append to the actor's board;
- payment tapping before creature entry;
- the current fresh ID, with next ID incremented exactly once;
- zero damage, untapped entry, and `sick = true` (also stored for lands, where
  sickness has no rules effect);
- the land-played flag set only by land play;
- the other seat and all other Game fields unchanged, including RNG.

`play_rejected`, `cast_rejected`, `invalid_index`, `insufficient_mana`, and
`illegal_unchanged` check rejection and complete state preservation. Rejection
does not require a spare ID: it also covers empty hands after all cards have
entered, arbitrary out-of-range `usize` indices, insufficient color/total,
a second land, and using the wrong deployment action for the card type.

## Initialized and preserved safety

`DeploymentInvariant.Inv` contains the existing full `TwoDeck.Valid` predicate
and the additional bound

```
next ID ≤ total cards on both boards and in both graveyards
```

This is an inequality because discarded cards may enter the graveyard without
having received a permanent ID. Conservation of 80 cards plus a selected card
still in hand implies the next ID is **strictly below 80**. Thus entry increments
fit in `u8` without assuming capacity separately on each accepted move.

`initialized` checks `Game.new` for every seed and deck pairing. `from_opening`
transfers every established GH-4 opening invariant, including arbitrary legal
mulligans and bottom choices, into this invariant. `abstract_effect` connects
actual extracted action results to the independent natural-number state update.
`play_valid` and `cast_valid` then prove total action correspondence and preserve
full validity and the ID bound. The mathematical preservation proof checks card
multiset conservation, board-ID uniqueness, every existing ID below the next
ID, deck-derived zone bounds, entry damage/toughness, phase/actor bookkeeping,
combat consistency and outcome conditions.

## Gate and remaining coverage

`./scripts/check-engine` regenerates the same production sources, checks hashes,
compiles all seven new modules and audits the transitive axioms of registered
refinement roots. `./scripts/verify` includes this gate with the existing Cargo,
Bazel, catalog and CLI checks. Tests supplement these universal proofs.

This stage proves the main-phase deployment transitions and their invariant
preservation. Combat, phase advancement/cleanup/draws, observations, and
whole-game history composition remain assigned to GH-6 through GH-9. Those
transitions must preserve the same invariant before a whole-game reachable-state
claim is made. Main2 is covered by the same universal transition theorems; this
stage does not claim to verify the intervening combat/turn trace. Whole-rule
registry rows remain `extracted` where their inventories include unproved
`Game.apply` branches. Do not describe the whole Rust engine as verified.
