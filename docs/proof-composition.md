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

## Remaining release obligations

The existing mana-choice theorem establishes equal future affordability after
spending equal numbers of eligible monocolored lands. It does **not** establish a
trace equivalence with an explicit floating-mana model, unused-mana expiration,
or deliberately tapping a land without spending its mana. The rules-scope prose
is not a formal proof of those abstractions.

There is also no expanded priority/stack model with a checked equivalence to the
collapsed API. Constructive complete attack/block/allocation histories cover all
complete supported decisions, but do not by themselves prove an equivalence of
priority windows and observable incremental substeps. A suitable equivalence must
state which intermediate observations and tapped-land identities are abstracted;
raw observation equality is stronger than the existing payment theorem.

Signed-versus-saturated terminal-life outcome equivalence is already checked by
`TurnOutcomes.signed_life`; exact negative numerical life is intentionally not
preserved. That theorem does not discharge the two unrelated abstraction gaps.

Consequently the broad rule rows remain `extracted`. The default coverage gate
now rejects every unproved required row. `scripts/verify` still rebuilds all
registered proofs and audits their axioms/types before this final completion
gate fails. `check-coverage --structural-only` exists for inventory regression
tests and the earlier structural pass; it is explicitly not release evidence.
The verification path always runs the strict default completion check last.

The initial candidate passed the predecessor-style gate, but fresh independent
review correctly rejected that gate because it allowed all twelve required rows
to remain unproved. The corrected gate has no partial-coverage success state.
The downgrade test checks every required row individually; mutation tests first
require the unmodified structural baseline to pass, avoiding vacuous rejection
from unrelated incomplete rules.

GH-9 and the milestone remain incomplete. The remaining proofs and a fresh
successful full verification/review are necessary before delivery. This is an
explicit failing release gate, not a weakened definition of full verification.
