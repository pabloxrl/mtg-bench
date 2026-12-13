# Turn, cleanup and outcome correspondence (GH-7)

> This is the historical stage proof map. References to later obligations or
> incomplete broad rows describe that stage; [GH-9 composition](proof-composition.md)
> now supplies the initialized whole-rules proofs and current release boundary.

The `Turn*.lean` modules check the existing production Rust through the pinned
Charon/Aeneas extraction. No runtime source, card, tool pin or generated
implementation changed. The scope is the green and white forty-card teaching
decks in all four ordered pairings, including mirrors.

## Exact transitions

`TurnOpening.first_draw_skip` checks the exported `advance_mulligan` entry to
first main once both players have kept and all chosen bottom cards are done.
It preserves both entire seats and the turn counter: there is no first-player
first-turn draw. The opening invariant establishes those prerequisites.
`TurnOpening.declaration` and `bottom` retain the new invariant through redraws
and bottom choices, including the seven-mulligan boundary.

`TurnPass.pass_main1` enters Attack. The existing checked FinishAttacks split
enters Main2 immediately for empty combat, otherwise transfers the actor to the
defender for Block. FinishBlocks and Assign retain the checked pending/complete
combat split and return to Main2 after resolution. `TurnCombat` lifts all five
combat transitions to the strengthened invariant without changing the combat
specification or assuming new facts about their results.

`TurnAPI.pass_main2` and `discard` connect actual exported actions to
`TurnCleanup.Effect`. Pass enters cleanup; Discard removes the selected hand
index in order and appends exactly that card to the graveyard before cleanup.
`TurnBounds.mandatory_discard` checks that the Cleanup menu contains every
in-range Discard and Concede, and no Pass or other action. The public validity
predicate requires more than seven cards in Cleanup. The cleanup guard leaves
every field unchanged while more than seven remain, so damage cannot disappear
before the mandatory discards are complete.

Once the hand has at most seven cards, `TurnCleanup.cleanup` proves both whole
board damage-clearing passes precede active-player change, untap and draw.
`TurnSeats` proves total loops, ordered board results, safe indices, and framing
of all other seat fields. There is no observable action or state-based-action
window between the clearing passes; the boundary represents simultaneous damage
removal. All permanents lose damage. Only the next active player's permanents
untap and lose sickness. The actor becomes that active player, the turn increments,
the land allowance resets, and the next phase is Main1. A successful draw pops
the last library card and appends it to the hand. A failed draw leaves the
library empty and selects the other player with reason EmptyLibrary.

`TurnPass` and `TurnDiscard` preserve the complete `TwoDeck.Valid`, conservation,
unique IDs, ID budget and draw budget through every guard/draw branch. In
particular, the temporary post-discard state with seven cards need not satisfy
the public Cleanup invariant: its validity is proved with Main2 as an internal
normalization, then the exact cleanup result restores the public invariant.
This normalization is a mathematical proof device; it is not runtime code or
an alternate engine.

## Outcomes and representation

`TurnOutcomes.concede_preserves` covers every phase, including opening, Block
and Damage. The winner is the other **deciding** player, so concession during
Block correctly awards the active player the game. The existing WrongPlayer
precheck still rejects out-of-turn callers. Concession preserves the complete
public invariant and ID budget; `TurnFrames.concede` also preserves the draw
budget.

Life-loss winner/reason and simultaneous resolution remain covered by
`CombatResolution.resolve` and the full combat preservation results.
`TurnOutcomes.signed_life` adds the representation statement: the extracted
saturating subtraction is zero exactly when signed rules life is nonpositive;
when remaining life is positive, it equals signed subtraction. The pool has
no life gain, payments of life, negative-life observers or effects that prevent
loss. Thus the representation preserves outcomes and all subsequent behavior,
although it deliberately does not preserve a negative terminal life numeral.

`TurnAPI.terminal_absorbing` quantifies over every action and either caller,
without a validity or phase assumption: an existing outcome yields GameOver,
the identical complete state, and an empty legal menu.
`TurnOutcomes.outcome_exact` checks the exported outcome accessor. Loss has
exactly Life, EmptyLibrary and Concession cases. EOF and decision budgets are
caller truncations, not a fourth rule outcome; the CLI labels them accordingly.
The CLI and its I/O remain outside the extracted rules proof.

## Initialized and preserved capacities

`TurnPreserve.Inv` extends the earlier invariant with `TurnState.DrawBudget`:

```
library_one.length + library_two.length + turn <= 81  (live)
library_one.length + library_two.length + turn <= 82  (terminal)
```

Opening has turn one and at most eighty library cards, even after London
mulligans. A successful turn-start draw removes one card and adds one turn;
a failed draw adds one final turn and immediately terminates. Deployment,
combat and concession never replenish libraries or advance the counter.
`TurnFrames` and `TurnCombat` prove those frames from the existing complete
extracted effects, including both pending and resolving combat branches.
`TurnOpening` initializes/preserves the potential during opening; `TurnBudget`
proves its cleanup preservation. None of the public Pass/Discard preservation
theorems assumes a fresh turn-capacity bound.

`TurnBounds.turn_bound`, `pass_bounded` and `discard_bounded` derive at most 81
for a live turn and 82 including terminal states, within the public conservative
83-turn capacity. This establishes that an indefinitely advancing live game is
impossible. Early life loss or concession may finish sooner. These are rules
bounds, not a promise that an external caller will supply another action or
that a finite decision budget completes a game.

`TurnBounds.card_bounds` retains forty-card zone bounds and the eighty-ID cap.
The earlier conservation, deployment capacity and combat arithmetic proofs
remain intact. Their conservative combat proof bounds (including the 16,000
ledger bound) fit u16; no stronger performance or tight damage-bound claim is
introduced here. The turn increment is checked using the derived live bound,
not u16 saturation or an unchecked overflow assumption.

## Why priority and resolution may be collapsed

The checked catalog contains only basic lands and vanilla creatures. A land's
only relevant activation produces mana, already represented during payment;
there are no triggers, non-mana abilities, instants, flash, prevention or
replacement effects. Creatures can be cast only by the active player in a
main phase with an empty stack. Once that player commits to a creature spell,
neither player has a non-mana response. Mana abilities cannot affect its
resolution; unused mana cannot carry into another phase. Consequently the
forced passes and the spell's resolution have one relevant successor: the
paid-for creature enters, untapped, sick and undamaged, as proved by deployment.

Likewise, no supported card can change the board between combat decisions or
between the collapsed untap/upkeep/draw and cleanup boundaries. Passing a main
phase remains an explicit choice because another land or creature might still
be playable; it is not collapsed. Concession remains available to each deciding
player. Out-of-turn concession and intentionally wasting mana remain the explicit
API restrictions in `rules-scope.md`. This argument relies on the closed catalog;
adding any response, trigger or negative-life observer requires revisiting it.

## Evidence and remaining project boundary

The registry lists individual refinement statements and their exact premises.
Broad shared-function rows stay `extracted` under the unchanged registry policy;
conditional action proofs do not promote the entire `Game.apply` declaration.
`check-engine` rebuilds every new module after genuine extraction and audits
transitive axioms and the production declarations mentioned in each claim.

The initialization and per-transition preservation components now include the
turn stage. The subsequent interface stage still owns full menu/API rejection
and observation boundaries; GH-9 still owns the final induction relating all
whole-game histories and observations, including the final branch audit. This
is not a whole-engine or machine-code verification claim. Exact clean-candidate
verification and fresh independent-review evidence are recorded in the issue
workpad and PR. No new runtime performance claim is made for proof-only changes.
