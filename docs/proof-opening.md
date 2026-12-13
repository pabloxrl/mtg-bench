# Opening correspondence (GH-4)

> This is the historical stage proof map. References to later obligations or
> incomplete broad rows describe that stage; [GH-9 composition](proof-composition.md)
> now supplies the initialized whole-rules proofs and current release boundary.

The production Rust is unchanged. The pinned Charon/Aeneas pipeline extracts
`crates/engine/src/lib.rs`; the following hand-written Lean proofs check that
extraction. They quantify over every `U64` seed and both deck choices for each
seat, including mirrors. Tests are supplementary, not the quantified evidence.

## Initialization and shuffle

`Opening.game_new_spec` proves the exported constructor establishes life 20,
seven cards in hand, 33 in library, empty graveyard/board, each original deck's
card multiset, and `TwoDeck.Valid`. `OpeningInvariant.initialized` establishes
the stronger opening invariant used by the action proofs.

`Opening.random_refines` identifies the actual generator with `ShuffleBits.next`
and `mix`: 64-bit wrapping addition, multiplication, XOR and shifts.
`Opening.rejection_refines` identifies the accepted output and advanced RNG
state with `Opening.sample`. These are exact deterministic functions, with no
ideal, independent, uniform or cryptographic randomness claim.

The rejection proof has no termination assumption. `ShuffleBits.unmix_mix`
checks the inverse of the two odd multipliers and XOR shifts. For each of the
40 possible outputs below 40, `after_small` checks that the next output is at
least 40. `no_consecutive_small` transports that result to **all** generator
states using the inverse. Thus thresholds at most 40 need at most two draws.
This finite check enumerates small outputs, not a sampled set of seeds. Lean's
kernel checks algebraic XOR/shift identities and closed finite arithmetic; no
native decision procedure is trusted.

`ShuffleExact.run` is an independent structurally recursive Fisher–Yates model
on ordered lists. `ShuffleExact.shuffle_exact` proves equality of both the
complete ordered result and final RNG state with that model, as well as total
termination and permutation. `OpeningExact.initial_complete` carries this exact
result through both constructor calls, threading the first seat's final RNG
into the second. `OpeningExact.declaration_complete` carries exact order and RNG
through exported Keep/Mulligan: no redraw before declarations finish, then
`RoundExact` sequences the two eligible redraws with one shared RNG.

`shuffle_body_spec` checks a descending Fisher–Yates iteration with the actual
wrapping rejection threshold, remainder index and swap. `shuffle_spec` proves
total termination and permutation preservation for any pile of at most 40
cards and any RNG state. Its outer measure is the descending index; the inner
rejection bound above closes the nested loop. `draw_seven_spec` additionally
preserves exact order: remaining library appended to reversed drawn hand is
the original library. `CardMoves.remove_spec` proves exact indexed removal.

## London declaration rounds

The interpretation is the one pinned in [rules-scope.md](rules-scope.md): public
starting-player order, all eligible declarations before redraws, kept players
excluded from subsequent rounds, then pending bottom selections before the
next declaration round. The existing Rust already implements this behavior;
no rules correction or runtime refactor was needed.

`OpeningTransition.DeclarationEffect` specifies both paths. A pending player
means only the declaration and deciding player change. With no pending player,
`OpeningRound.Resolved` specifies each seat: a mulligan redraws seven, conserves
cards, increments its count, and sets that many pending bottom selections;
a keep leaves its seat/counts unchanged and marks it kept. The round proof
checks the actual extracted redraw loop and both copies emitted for Keep and
Mulligan. Previously kept seats cannot have a mulligan declaration.

`OpeningInvariant.declaration_preserves` proves the exported `Game.apply`
Keep/Mulligan branches terminate successfully, satisfy `DeclarationEffect`, and
preserve `Inv`. The chosen Mulligan requires count below seven; the exact menu
proof excludes it at seven. `OpeningInvariant.bottom_preserves` proves the
exported Bottom branch satisfies `BottomEffect` and preserves `Inv`: remove
the selected hand index, insert at `mulligans - remaining_bottom`, decrement
remaining count, and advance. This insertion position preserves the user's
selection order at the bottom of the library (library draws pop its last card).

`Mulligan.advance_refines` connects the actual scheduler to the foundation
state relation: first pending bottom player, otherwise first unkept player,
otherwise the active player's first main phase. `advance_exact` also exposes
the exact unchanged fields. Selectors prove starting-player order and exclude
kept/already-declared players.

## Preconditions and API boundary

`OpeningInvariant.Inv` includes life/empty zones, card conservation, the hand
size equation `hand + mulligans = 7 + remaining_bottom`, counts bounded by seven,
kept-player exclusion, declaration bounds and phase/actor consistency.
It is initialized by the exported constructor and preserved by both declaration
choices and every valid Bottom index. `OpeningInvariant.valid` proves that this
stronger predicate implies `TwoDeck.Valid` through `TwoDeck.abstract`. Thus the
helper bounds are established and preserved, not assumed for reachable opening
states. These step results compose for any finite sequence of opening actions,
including the transition to first main; subsequent gameplay is a later stage.

`OpeningAPI.menu_spec` proves the exact opening action menu.
`illegal_unchanged`, `wrong_player` and `game_over` prove rejection leaves the
complete state unchanged, including RNG. `concede_spec` proves the exact
concession result; `concession_valid` proves its foundation validity.

## Evidence and remaining scope

Run `./scripts/verify`. `scripts/check-engine` regenerates actual production
extraction, checks the unchanged source/output hashes, compiles every proof
module in order, and runs the statement/dependency audit. The coverage registry
names exported roots and relevant helper claims with their explicit domains.
The trusted boundary remains Lean, pinned extraction and upstream library
models, Rust/compiler/platform and allocation resources; this is not a
machine-code proof. No loop-termination or randomness assumption is added.

The registry's broad London row also inventories non-opening `Game.apply`
branches. It remains `extracted`; checked opening claims are recorded separately.
Likewise generated implementation-only loop declarations are not advertised as
individually refined merely because a root theorem uses them. Mana, deployment,
combat, cleanup, observation privacy, full histories/copy isolation, and whole
game refinement remain later obligations. Do not describe the whole Rust engine
as verified.
