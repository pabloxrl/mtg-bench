# Player interface correspondence (GH-8)

> This is the historical stage proof map. References to later obligations or
> incomplete broad rows describe that stage; [GH-9 composition](proof-composition.md)
> now supplies the initialized whole-rules proofs and current release boundary.

The `Interface*.lean` modules check the production Rust extracted by pinned
Charon/Aeneas. Scope remains the two forty-card teaching decks in all four
ordered pairings, including mirrors. Runtime rules, cards, dependencies and
extraction pins are unchanged. The added Rust regression is supplementary.

## Menus, acceptance and rejection

`InterfaceMenu.Menu` assembles the existing independent opening, deployment,
combat and cleanup menu specifications. It specifies ordered lists, including
the public seven-mulligan limit, in-range bottom/discard indices, affordable
casts, the one-land allowance, eligible attackers/blockers, the first pending
damage assignment, Pass/Finish choices, concession and empty terminal menus.
`InterfaceMenu.total` proves that extracted `Game.legal_actions` terminates and
returns exactly that relation under the established public invariant.

`InterfaceAPI.Legal` adds live-state and deciding-player requirements to this
rules relation. `menu_iff` proves menu soundness/completeness for each API
substep. `apply_exact` proves that **every** typed caller/action pair terminates,
succeeds exactly when Legal holds, and otherwise returns the identical entire
Game. This is state equality, including RNG and ordered zones, not a selection
of unchanged fields. Existing `OpeningAPI.wrong_player`, `game_over`, and
`TurnAPI.terminal_absorbing` retain their exact error/terminal contracts.
`InterfaceIndices.rejected` explicitly covers out-of-range Bottom, PlayLand,
Cast and Discard indices in every live phase. Invalid combat IDs are excluded
by the eligibility/reference relations; the same full-state rejection theorem
applies. These results connect the public guard to the stage rules; the existing
exact transition-effect theorems remain the correspondence for accepted moves.

Completeness is not restricted to individual menu entries. The retained
`CombatAttackComplete.complete` constructs every distinct optional eligible
attacker list followed by FinishAttacks. `CombatBlockComplete.complete_finish`
constructs every legal blocker mapping followed by FinishBlocks.
`CombatAllocationPlan.finish_complete` constructs every complete legal damage
distribution through at most 202 public API actions, permitting overassignment
without a lethal-first restriction. These existing theorems are also linked
from the public-interface registry row. London bottom choices retain the
opening proof's exact ordered removal/prepend effect and every in-range choice.
Incremental choices are not extra priority windows; scope remains as documented
in `rules-scope.md`.

## Initialized and preserved safety

`InterfaceSafety.Domain` combines `TurnPreserve.Inv` with the stronger opening
bookkeeping invariant whenever the state is live and in Mulligan or Bottom.
`initialized` derives it from actual `Game.new`, for every seed and deck pair.
`InterfacePreserve.accepted` preserves the full combined predicate. Its stage
proof uses exact extracted effects: opening actions preserve their bookkeeping;
other phases cannot reenter opening; concession makes the live-opening
condition inapplicable. `InterfaceClosed` proves the relevant phase frames for
deployment, combat resolution and cleanup.

`InterfaceAPI.preserves` extends preservation to arbitrary calls, including
rejections and post-terminal attempts. Thus no caller has to reassert an
unproved opening, capacity or indexing assumption at each step. The total
weakest-precondition statements exclude Rust failure and divergence, rather
than assuming successful execution. Finite histories are covered by
`InterfaceReplay.total` and `seeded_total`. Allocation failure, compiler/runtime
correctness and the upstream owned-container models remain the declared trust
boundary; this is not machine-code verification.

## Information flow

`InterfaceInformation.Same viewer g h` is an explicit relation on authorized
information. It requires equal actor, active player, turn, phase, outcome,
public land allowance, combat choices, kept-hand status, public mulligan counts
and declarations, both life totals, own ordered hand, both hand/library sizes,
and both ordered public boards/graveyards. The land allowance is public turn
history that affects legal choices even though Observation does not expose a
separate boolean for it.

The relation imposes **no equality** on opponent hand identities, either
library's identities/order, RNG, next permanent ID, or internal bottom counters.
Both states satisfy the established public invariants; arbitrary hidden changes
need not preserve those invariants, but every invariant-respecting change is
quantified. `menu_transport` proves that the phase rules are unaffected by such
changes. `next_unique` proves uniqueness of the first pending combat allocation,
so the relational damage menu is functional rather than assumed deterministic.

`InterfaceObserve.exact_view` checks the extracted observation constructor,
including every cloned vector and public declaration. `menus_equal` proves
ordered actor-menu equality. `noninterference` proves identical entire
observations for either viewer, with empty menus for nonactors and terminal
states. `total` also proves observations return. This is an information-flow
proof, not an assertion that private Rust fields are inaccessible. It concerns
current observations; a later draw may legitimately reveal a formerly hidden
card. Seeds/replay logs remain omniscient debugging artifacts.

## Deterministic replay and owned copies

`InterfaceClone.game` proves the actual extracted derived `Game::clone` returns
the identical complete value with no invariant or successful-execution premise.
The proof checks owned seats, hands, libraries, boards, graveyards, combat
vectors, arrays, declarations, outcome and RNG. The whole Clone symbol is now
marked proved-refinement; shared phase-dependent symbols retain the registry's
unchanged conditional-proof policy.

`InterfaceReplay.replay` is a mathematical fold of extracted `Game.apply` over
explicit typed caller/action pairs, retaining the state after typed rejections.
It is not a second rules implementation or a new runtime replay API.
`seeded_total` proves every finite typed log from actual initialization returns
a state satisfying Domain. `seeded` proves identical inputs yield identical
computations, and totality makes that equality nonvacuous. The existing
initialization proofs retain exact shuffle order and RNG correspondence.

`isolated_total` composes three actual extracted clones and arbitrary finite
API replay. It returns unchanged original and sibling values together with the
changed branch. The translation's ownership semantics are relevant: Rust Game
contains owned values and Vecs, with no shared mutable pointer or interior
mutability. This proves value isolation for that actual representation, within
the declared translation/container trust boundary. Clone remains an internal
search primitive; no hidden-state policy API, search algorithm, training or
undo feature was added. The existing bot consumes Observation only.

## Checks and remaining boundary

The new Rust test traverses all eight phases over all four deck pairings,
perturbs hidden hand/library/RNG information, compares both observations, and
checks original/sibling isolation and deterministic branch replay. The existing
512-seed rejection/replay/invariant test remains intact. These are regressions,
not replacements for the proofs.

`./scripts/verify` includes genuine extraction, source/generated hashes, every
predecessor proof, these modules, coverage validation and transitive axiom/type
audits. Exact committed-candidate verification and independent-review receipts
are recorded in the GH-8 issue workpad and PR. No runtime performance improvement
is claimed for this proof/test-only change.

GH-9 still owns the final independent whole-rules trace/observation refinement
composition and release audit. The interface invariant and replay safety
induction here do not assert that final theorem or promote the whole engine to
formally verified. CLI, policy quality, I/O and machine code remain outside the
rules proof.
