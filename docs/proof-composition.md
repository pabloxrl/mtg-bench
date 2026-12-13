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
change from 20 to 19. The behavioral mutation checks provenance rejection; it
must not be described as a mutation whose regenerated implementation was proved
incorrect by Lean. A separate disposable Lean source copy renames `accepted_effect` while retaining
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

The registry now marks **two of twelve** required rule rows proved (catalog/decks
and histories/copies); all nine newly registered theorems are also retained in
`required-theorems.txt`. Every old claim remains in that inventory. The partial-row
negative test now removes all but the catalog-table claim from the completed
catalog row and verifies that the gate rejects the incomplete coverage.

## Remaining release obligations

The new resource language theorem does not yet lift to complete expanded game
histories with casting zones, combat, phase order and authorized observations.
That connection, including the precise projection of resource observations,
remains required. Equality of raw menus cannot be inferred from resource-trace
language equality. The earlier payment-choice theorem remains useful for
identical monocolored land choices but is not by itself a whole-game proof.

There is also no expanded priority/stack model with a checked equivalence to the
collapsed API. Constructive complete attack/block/allocation histories cover all
complete supported decisions, but do not by themselves prove an equivalence of
priority windows and observable incremental substeps. A suitable equivalence must
state which intermediate observations and tapped-land identities are abstracted;
raw observation equality is stronger than the existing payment theorem.

Signed-versus-saturated terminal-life outcome equivalence is already checked by
`TurnOutcomes.signed_life`; exact negative numerical life is intentionally not
preserved. That theorem does not discharge the two unrelated abstraction gaps.

Ten broad rule rows remain `extracted`. The default coverage gate rejects every
unproved required row. `scripts/verify` rebuilds all registered proofs and audits
their axioms/types before the final completion gate. Structural-only checking is
not release evidence. No gate, acceptance criterion or controller policy was
weakened. GH-9 remains incomplete until full verification and fresh independent
review pass for the exact candidate.
