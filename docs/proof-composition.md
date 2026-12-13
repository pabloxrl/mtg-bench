# Composed stage refinement and release audit (GH-9)

The composition covers the existing green and white teaching decks, all four
ordered pairings and every finite typed caller/action history. It does not
establish full Magic equivalence. **The formal-verification milestone remains
incomplete** while the expanded mana/priority abstraction obligations below
remain open. No whole-ruleset release claim is authorized by this document.

## Composition

`Composition.Effect` assembles the earlier independent stage specifications. It
has a case for every Action constructor: exact declaration/redraw order and RNG,
chosen bottom order, payment and deployment, attack/block declarations, damage
assignment and simultaneous resolution, both main-phase passes, cleanup discard
and concession. It does not invoke extracted `Game.apply` or another runtime
transition. It reuses the already reviewed mathematical effects over the typed
state representation; it is not an executable replacement engine.

`accepted_effect` eliminates every Phase constructor and obtains its exact effect
from the corresponding exported-root theorem. Its safety premises come from
`InterfaceSafety.Domain`. `step_refines` combines that result with total API
acceptance/rejection and preservation. `Step` requires success exactly when the
independent menu/actor relation allows the call, identical full state after any
rejection, and the specified effect after success. All typed calls, including
wrong-player, invalid indices/IDs and post-terminal attempts, are included.

`History` composes those mathematical steps, retaining an intermediate state and
typed response at every call. `initial_refines` establishes exact initialization:
both shuffled ordered libraries/hands, RNG, life and empty zones, starting
player/actor/phase, counters, kept/declaration/bottom arrays and the full safety
domain. `initialized_history` inducts over arbitrary finite logs from that actual
extracted constructor. No caller assumes an invariant anew per move.

`ObservationSpec` describes the authorized fields and the independent phase menu,
with an empty menu for nonactors. `initialized_observation` composes constructor,
history and extracted observer. The existing information-flow theorem remains
separate: current observations agree for states with the same authorized
information; it does not promise that later draws disclose nothing.

Total weakest-precondition results exclude extracted failure and divergence.
The inherited initialized/preserved card, ID, allocation, opening and turn
potential bounds discharge arithmetic/index preconditions. Finite logs terminate
even with repeated rejected calls; this does not assert that a hostile caller
cannot submit an infinite sequence of invalid calls. Shuffle rejection termination
is inherited from the earlier bounded deterministic proof, not from randomness.

## Audit and regression gates

`check-engine` regenerates the actual pinned Charon/Aeneas LLBC and Lean outputs,
checks source/configuration/output hashes, rebuilds every predecessor and new
proof, and audits all registered theorem types and transitive axioms. The only
allowed logical axioms remain `propext`, `Classical.choice` and `Quot.sound`.
No handwritten game axiom or opaque game implementation is permitted.

The additional LLBC audit resolves Charon's deduplicated item-name graph and
requires a structured translated body for every project function (66 in the
current extraction). Upstream opaque standard-library declarations are distinct
from project functions; their generated identifiers remain explicitly inventoried.
The checked-in `required-theorems.txt` preserves the reviewed theorem inventory
independently of rule references, so deleting a theorem and its references is
still a coverage failure. Changes to this inventory require review.

Disposable-copy regressions cover missing obligations, missing symbols, removed
registered theorems (also with their references removed), generated proof holes,
opaque LLBC game bodies, stale source/extraction and a concrete starting-life
change from 20 to 19. The retained regenerated behavioral mutation changes production Rust starting life
to 19, runs the pinned extraction, checks both generated modules and prerequisites,
and fails in `Opening.seat_new_spec` on 19 versus 20. This is separate from the
faster source-freshness rejection test. A separate disposable Lean source copy renames `accepted_effect` while retaining
its dependent proof; Lean rejects the missing theorem. The live gate separately
regenerates and checks the actual unmodified production source.

## Trust and exclusions

Lean's kernel, pinned Charon/Aeneas translation and reviewed upstream arithmetic,
owned vectors/slices/arrays and standard-library models form the logical/model
boundary. Compiler, allocator/resource availability, operating system and machine
execution are outside the proof. Rust uses owned values, with no shared mutable
state in Game. The production source and extraction configuration are unchanged.

String parsers, CLI formatting/I/O, the observation-only bot, benchmarks and test
harnesses remain outside the rules refinement. Their tests are preserved.
`check_invariants` is an extracted diagnostic, not the proof's validity oracle.
No result here claims all Magic, ideal randomness, compiler correctness or formal
GUI correctness. The existing CLI examples and baseline benchmark report remain
unchanged; no performance improvement is claimed for proof/audit changes.

## Additional checked coverage on resume

`Catalog.lean` closes the catalog/deck row: the extracted fourteen-entry constant,
all supported names/colors/numeric facts, land classification, exact deck lists
and 16/24 land/creature counts, enum comparisons and card clone. The card theorem
quantifies over `Fin 14`, the closed supported index domain. It does not expose
an arbitrary unchecked card index as a supported public constructor.

`Composition.initialized_isolation` closes the histories/copies row. Starting at
the actual constructor, it runs any finite typed past, clones the resulting state
three times through the extracted Clone, and runs an arbitrary finite branch.
The original and sibling remain identical; both the past and branch have composed
rule histories and preserved domains. No validity assumption is supplied by the
caller. Earlier deterministic-replay and clone results remain retained and audited.

`ManaTrace.lean` adds an explicit **resource** semantics with land activation,
spending, unused-mana expiration at boundaries, land entry and untap. `erase`
proves every finite expanded resource trace has a collapsed trace with at least
as much remaining mana capacity; `expand` constructs one-land-at-a-time
activations for every collapsed trace. `language` proves equality of finite
resource-event languages. The projection deliberately erases activations,
floating mana and land identities. It does **not** assert equality of tapped
boards or legal menus: wasting mana can leave the expanded state with fewer
resources, including across first-main to second-main boundaries.

`payment_trace` connects existence of an explicit activation/spending trace to
the actual extracted `Game.payment` result, including failure when unaffordable.
`initialized_payment` derives this result after every finite typed history from
`Game.new`, for live main-phase hand cards. Bounds and monocolor follow from the
initialized/preserved domain. The language and activation lemmas occur in the
transitive dependencies of this registered refinement theorem and are therefore
included in the axiom audit. This is partial mana abstraction coverage, not an
unconnected replacement implementation or a full expanded-game simulation.

`Diagnostics.initialized_checked` proves that the actual diagnostic terminates
successfully after every initialized history. Its accumulator uniqueness and
capacity, supported card and nonlethal-survivor conditions are derived from the
preserved proof invariant. `initialized_api` exposes all public operations on
reachable states, and `initialized_information` roots current noninterference in
two independently initialized histories. `ReachableDecisions` similarly roots
constructive complete attack, block and damage decisions without per-move state
assumptions. `Representation` checks exact equalities for duplicate extracted
redraw helpers and enum operations.

The registry marks **ten of twelve** required rows proved against the independent
stage specifications. Mana/deployment and whole game remain incomplete pending
the abstraction obligations below. Every previous theorem remains retained.
Private-helper coverage is supported by `refinement-dependencies.json`, generated
from Lean-checked proof values rooted in unconditional initialized theorems.
Traversal follows project theorem terms and proposition-valued proof auxiliaries;
it never follows generated implementation bodies or ordinary specification
definitions. Each generated helper has a retained witness chain. Fresh generation
must exactly match the retained report and source hashes. A separate
`required-rule-coverage.json` prevents dropping required declarations from a row.
Negative checks remove witnesses and obligations, forge a dependency edge, insert
a generated call-graph intermediate, add a root assumption, and stale a source.

`Priority.lean` models consecutive passes and per-player land activations,
including resetting the pass count after an activation. A decreasing measure
bounds every quiet window; constructive scheduling proves equality of activation
languages after pass erasure and exact projection into expanded resources.
`initialized_windows` derives the budgets and actual main-phase deployment timing
from reachable states. This models quiet windows, not a complete stack simulator.

`ManaGame.lean` proves exact land/ready counts through deployment, attacking,
simultaneous damage and deaths, damage clearing and next-player untap.
`ManaHistory.transition` checks every actual action and atomic rejection against
labeled resource events. `initialized` composes those events over arbitrary
finite typed histories; `initialized_observation` starts at zero lands and ends
at the exact resource budgets exposed to either actual observer, alongside full
stage observation correspondence. Labels are tied to the game steps, not chosen
arbitrarily to fit endpoints. These are forward realizations of actual histories;
they do not assert raw observation equality after deliberate mana waste.

`Substeps.initialized` proves that every finite batch of attack/block/allocation
micro choices keeps the actor, active player, turn and RNG unchanged. Any other
player's attempted action is rejected atomically at the end of every such prefix,
including concession under the declared deciding-player API. Finish actions are
explicit boundaries, not micro choices. This rules out opponent intervention;
full observable atomic-decision correspondence remains a separate obligation.

`ManaObservation` defines the precise equal-payment projection: all permanent
fields and board order remain, except which interchangeable basic lands are
tapped; both availability budgets remain. It preserves combat menus and power,
creature deaths, damage clearing, untap and future same-color affordability.
`ManaView.initialized` lifts that relation to identical actual legal menus in
every phase and equal projected full authorized observations for independently
initialized histories. No additional authorized fields or legal menus are discarded by the
observation projection.

`ManaDeployment.initialized_complete` directly connects accepted reachable casts
to every explicit eligible equal-cost choice. It constructs a bounded alternative
deployment, proves its downstream API domain, and proves projected observations
and actual menus equal. Existence is checked, not assumed through an empty effect
premise. These results address land identities; `ManaBisim.payment_futures` now proves preservation across every future typed
game history, including rejection, all phases and terminal states. The proof
transports all state fields through deployment, cleanup, combat resolution and
every decision branch. Arbitrary delayed/wasted floating mana remains separate.

`DecisionTrace.initialized` strengthens complete-choice reachability to explicit
successful runtime action logs, with deck-derived bounds and exact full authorized
observations at the decision boundary. `Execution` records each actual successful
call; `replay` proves that its fold returns the same final state. This is compatible
with visible intermediate choices and does not claim their observations are equal
to the endpoint. `TerminalLife.initialized` additionally lifts the signed-life
lethal outcome correspondence through reachable-state safety to actual extracted
combat resolution whenever no damage assignment remains.

## Remaining release obligations

The forward connection from actual initialized game histories to expanded resource
histories is checked, including the public endpoint budgets. The reverse direction
still needs a full game relation: an arbitrary expanded resource trace alone has
no casting zones, combat legality or hidden information. Equality of raw menus
cannot be inferred from resource-language equality. Wasting mana can reduce
available casts and changes public tapped flags; any full abstraction equivalence
must state its projection and treatment of that deliberate waste explicitly.

Quiet priority windows now have checked scheduling and erasure equivalence. The
remaining work is composition with creature-spell resolution and game-observation
histories. Constructive complete attack/block/allocation histories cover all
complete supported decisions, but do not by themselves establish observable
substep equivalence. The full correspondence must specify which intermediate
observations and land identities are abstracted and preserve meaningful decisions.

Signed-versus-saturated terminal-life outcome equivalence is already checked by
`TurnOutcomes.signed_life`; exact negative numerical life is intentionally not
preserved. That theorem does not discharge the two unrelated abstraction gaps.

Two broad rule rows remain `extracted`. The default coverage gate rejects every
unproved required row. `scripts/verify` rebuilds all registered proofs and audits
their axioms/types before the final completion gate. Structural-only checking is
not release evidence. No gate, acceptance criterion or controller policy was
weakened. GH-9 remains incomplete until full verification and fresh independent
review pass for the exact candidate.
