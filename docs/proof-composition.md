# Composed rules refinement and release audit

GH-37 extends the initialized shared model to fourteen fixed forty-card
constructors, all 196 ordered compositions and 60 reviewed definitions. It adds
captured ETB/death events with APNAP placement, typed tokens, persistent counters
and selected static/prevention semantics. See [the precise shared-effect scope](triggered-effects.md).

`SharedEffectReplay.initialized` relates arbitrary actual API histories to exact
independent action effects, specified menus and observations, including atomic
rejection. `SharedGlobalObserve.noninterference` retains the information boundary.
`SharedSafeReplay.initialized` establishes the runtime diagnostic after all such
histories, including terminal outcomes. Recipe credits initialize and preserve
fresh identities, physical inventory and allocation/counter/event bounds;
finite physical-card inventory is never used as a token-capacity argument.

`SharedProgressReplay.initialized` gives strict descent across all accepted live
non-concession transitions and fewer than 105,840,000 accepted live calls.
`SharedCompletion.initialized` independently supplies non-concession availability
and an actual continuation to a rules outcome. Rejected calls may stutter. These
bounds are conservative proof bounds, with no runtime truncation. All 26 required
rule rows and the earlier mandatory roots remain release gates, together with
fresh extraction, full local verification, real reference engines and independent
review on the exact candidate. The new forty-card fixtures remain internal.

The GH-36 and earlier sections below record the retained predecessor boundaries.

GH-36 extends the initialized model to twelve fixed forty-card constructors,
all 144 ordered compositions, and the 52 reviewed definitions. Typed activations
share payment, target and instruction semantics with spells. The independent
`ActivatedActionSpec.Effect` distinguishes immediate mana from captured stack
programs; the public `Composition` and `Ruleset.checked` roots consume it.

`ActivatedGlobal.Inv` is initialized and preserved at every continuing decision.
Separate `ActivatedCoreHistory`, `ActivatedHealthyHistory` and
`ActivatedDiagnosticHistory` retain physical inventory, battlefield health and
runtime diagnostic bounds even after terminal outcomes and rejected calls.
Physical inventory excludes captured abilities. `ActivatedPotential` separately
bounds stack growth using floating mana, available source credits and undeployed
cards. `ActivatedStackHistory` preserves ordinary-card versus captured-program
typing. These are proved conditions, not caller-supplied per-move assumptions.

The resource trace includes produced floating mana and its expiration. The
collapsed basic-land trace retains that balance separately from deferred land
credit. Source-choice equivalence and resource-inclusion proofs transport actual
activated choices and mixed-stack resolution. Their initialized roots, observation
isolation, rejection atomicity and complete damage-allocation roots remain gates.

The 22 required coverage rows preserve every original obligation and add explicit
activation cost/restriction, source-menu/payment and mixed-stack obligations.
See [the activation scope](proof-activated.md) for selected definitions and trust
boundaries. Component checks alone are not release evidence: full verification,
live references and fresh independent review must pass for the exact committed
candidate recorded in the PR and issue workpad.

The following GH-34 migration notes are historical checkpoints:

GH-34 migration status: the whole-engine composition claims below describe the
previously integrated GH-9/GH-33 model. They are not a current full-refinement
claim for the explicit-stack source. The migrated combat completion components
now check actual priority passes, with bounds of 408 actions from a damage
allocation decision and 411 from FinishBlocks. Their closed-decision/protocol
conditions are now initialized and preserved by the migrated interface domain;
resource/observation consumers now compile individually. The full source rebuild,
live reference adapters, verification and independent review remain required.

The current priority components also check every legal non-pass choice against
the actual menu, including explicit payments and targets, and preserve the full
turn invariant. Checked empty-stack second passes now cover upkeep/draw (including
first-turn skip and empty-library loss), beginning combat, post-attackers, and
end-step cleanup. The mana ability proof derives its untapped land source from
the menu and preserves combat references. Resolving passes now preserve the full
turn invariant for creatures and supported damage spells, including pruned combat
entries and simultaneous outcomes. Every actual priority action, and every closed
opening/declaration/allocation/cleanup action, preserves the initialized window
and protocol compatibility condition through `InterfacePreserve.accepted`.
The constructor and API-history safety theorems quantify over all ten fixed
forty-card constructors, including the internal StackFixture; it remains absent
from CLI parsing. `Composition` now supplies independent exact effects for paid
and targeted casting, mana activation, waiting passes, resolving passes, and
empty-stack boundaries, and composes them into initialized typed histories.
`Diagnostics` includes stack-owned cards in each forty-card total. The resource
projection now retains actual floating mana: casting conserves all six payment
coordinates without tapping a board, activation taps one eligible source and
adds its color, and resolution preserves land budgets and mana. These checked
components now compose into initialized typed resource histories and actual
observed pool budgets. Cleanup pool expiration is an initialized and preserved
condition, rather than a caller premise. The downstream source-choice transport, bisimulation, resource-order, expanded
history and per-damage-step allocation roots now compile. A 763-declaration
axiom audit passes with only standard Lean logical axioms. The full source
rebuild and live Forge/XMage synchronization remain required before a
whole-engine refinement or release claim.

The original GH-9 milestone covered green and white teaching decks and their four
ordered pairings. The GH-33 extension covers nine fixed forty-card constructors
and all 81 ordered pairings; its [evidence and scope](proof-combat-advanced.md)
separate checked refinement from exact-candidate delivery gates. All original required rows retain
initialized composition obligations for every finite typed caller/action history. Release acceptance still requires the
full verification helper and fresh independent review on the exact committed
candidate. A passing structural registry check alone is not release evidence.

## Final initialization, step and observation theorem

`Ruleset.checked` composes the actual extracted constructor, any finite typed
history and either player's observer. It establishes the independent initial
state and history, the preserved safety domain, exact authorized observation and
legal menu, total successful runtime diagnostics, and the complete effect and
preserved preconditions of every next typed call.

`Composition.Effect` assembles the earlier independent stage specifications. It
has a case for every action: exact declaration/redraw order and RNG, bottom
order, payment/deployment, attacks/blocks, damage assignment and simultaneous
resolution, both main-phase passes, cleanup discard and concession. It does not
invoke extracted `Game.apply` or another runtime transition. `accepted_effect`
eliminates every phase and uses the corresponding extracted-code theorem.
`Step` requires success exactly when the independent menu/actor relation allows
it, identical full state after rejection, and the specified effect after success.
Wrong-player, invalid indices/IDs and post-terminal attempts are included.

`initial_refines` establishes the shuffled ordered libraries/hands, RNG, life,
empty zones, actor/phase, counters and opening arrays, together with every safety
precondition. `initialized_history` inducts from that constructor. No caller
supplies the desired invariant per move. `ObservationSpec` describes authorized
fields and the independent phase menu, with an empty menu for nonactors.
Current-information noninterference remains separate from any future disclosure
through draws. Clone isolation preserves complete originals and sibling states.

Total weakest-precondition results exclude extracted failure and divergence.
Initialized/preserved card, ID, assignment, opening and turn bounds discharge
integer and index obligations. Shuffle rejection termination uses the earlier
bounded deterministic proof, not a randomness assumption. Finite API histories
terminate even with rejected calls; infinitely submitting invalid calls is not a
finite game computation. `Diagnostics` derives the runtime check's accumulator,
uniqueness and capacity conditions from the stronger proof invariant.

## Exact abstraction boundaries

These projections have different purposes and are not interchangeable.

| Projection | Checked correspondence | Deliberately not asserted |
| --- | --- | --- |
| Basic-land source identities | `ManaBisim.payment_futures`: concrete source activations and transported future typed logs preserve projected observations and menus | Identical raw source-ID menus or tap identities |
| Floating/unused mana | `ManaExpanded` retains every actual action and physical endpoint; `ManaCompact` supplies a separate canonical upper budget; `ManaWaste` transports successful futures | Equality of physical budgets or menus after waste |
| Actual stack responses | `PrioritySpell.initialized`: paid/targeted announcement, arbitrary actual responses, current-top resolution and initialized observation/domain preservation | Unsupported spells, triggered or non-mana activated abilities |
| Declaration/allocation substeps | `AttackBatch`, `BlockBatch`, `AllocationMatrix`, `DecisionTrace`, `Substeps`: complete-choice soundness/completeness, actual response boundaries and exclusive ownership | Equality of each intermediate observation with the final decision |
| Terminal life | `TurnOutcomes.signed_life` and `TerminalLife.initialized`: signed lethal test and resulting outcome agree; positive life is exact | Negative numerical life after the terminal event |

### Mana choices, timing and waste

`ManaView` keeps exact priority, stack and pools. Its menu projection replaces
only each actual mana-source ID with an activation label, retaining one occurrence
per eligible source. Every other payment, target and action is retained exactly.
`ManaDeployment` proves actual paired source activations and casts preserve this
relation. `ManaBisim` transports every future typed call, including rejected
calls, to a concrete log with identical callers and projected decisions.

`ManaOrderTrace.successful` transports successful histories when the first
state has fewer ready lands. `ManaWaste.initialized` starts at an initialized
fresh empty-stack window, executes arbitrary actual activations and two passes,
and compares this with the two passes alone. The smaller budget preserves all
its successful continuations by inclusion. No synthetic deployment substitutes
for these runtime actions.

`ManaHistory` connects exact physical resource events to actual typed histories.
`ManaCompact` constructs a separate collapsed upper budget; it does not identify
this budget with the runtime pool after waste. `ManaExpanded` instruments the
actual API: its only move wraps a typed action, and erasure retains source IDs,
payments, targets and passes. Initialization and preservation establish exact
resource endpoints, complete domains and the quiet-cleanup condition. Every
successful actual history expands, and every independently legal action has a
successful extracted call and resource continuation.

### Priority and complete decisions

The pure `Priority` quiet-window model remains a restricted scheduling lemma.
The runtime stack theorem is `PrioritySpell.initialized`: both cast forms commit
payment and targets, arbitrary actual response histories preserve the domain and
observations, and a real second pass resolves the current LIFO object. Resolution
includes creature entry or ordered damage to still-legal targets, graveyard
movement, state-based removals and active-player priority. It imposes no quiet
response restriction on the actual histories.

`AdvancedAllocationLegality.initialized_safe` additionally establishes and
preserves legal player allocations and cleared allocation columns whenever
priority is open. `AllocationBatch` audits one actual damage step through its
next response window or terminal finish. `AllocationMatrix.initialized_finish`
proves FinishBlocks opens priority and carries these conditions through arbitrary
actual responses to later closed damage choices. Constructive whole-combat
completion separately uses actual passes between its damage matrices.

`AttackBatch` and `BlockBatch` prove both directions of the complete-choice
language, including empty choices, every attacker ordering and multiple blockers
on one attacker. `AllocationBatch` proves that every completed assignment batch
retains its combat snapshot, assigns full power and resolves simultaneously.
`AllocationMatrix` constructs a target function from the actual finite matrix;
`initialized_finish` proves its legality from FinishBlocks through completion,
including immediate resolution. The earlier target-completeness theorem and
`DecisionTrace.initialized` construct every legal distribution with bounded
successful actual calls and exact full observations at the boundary. No
lethal-first order or cap by blocker toughness is imposed.

`Substeps.initialized` proves that every micro-choice prefix keeps the actor,
active player, turn and RNG unchanged. Other-player calls are rejected atomically
at every such prefix. Finish actions are explicit boundaries. Intermediate
observations remain visible; this proof does not silently erase that API behavior.

## Trust, coverage and regression gates

Declared trust is Lean's kernel, the pinned Charon/Aeneas translation and reviewed
upstream arithmetic, owned vector/slice/array and standard-library models.
Transitive logical axioms are restricted to `propext`, `Classical.choice` and
`Quot.sound`. Compiler, allocator/resource availability, operating system and
machine-code execution are outside the proof. There is no handwritten game
axiom, admitted proof or opaque project game implementation.

`check-engine` regenerates actual pinned LLBC/Lean outputs, checks source/config/
output hashes, rebuilds every registered proof, checks theorem types and audits
transitive axioms. The LLBC audit resolves deduplicated item names and requires
structured translated bodies for all 66 project functions. Upstream opaque model
identifiers remain separately inventoried. Runtime diagnostics are not treated
as a proof oracle.

`refinement-dependencies.json` records kernel-inspected witness chains from
initialized theorem roots through project proofs to generated constants. It never
uses generated implementation call graphs or ordinary specification bodies as
proof evidence. Fresh generation must match retained witnesses and source hashes.
Exact duplicate redraw helpers have explicit checked equalities in
`Representation`. Completed rows cite unconditional roots and these equalities;
conditional predecessor lemmas remain retained, checked and used transitively.
`required-theorems.txt` and `required-rule-coverage.json` independently prevent
removing a theorem, obligation or generated declaration to make coverage pass.

Disposable-copy regressions remove obligations, symbols, theorems and their
references; forge proof edges; drop helper witnesses; insert generated proof
holes; make LLBC game bodies opaque; and stale source/extraction. A genuine
behavioral mutation changes production starting life from 20 to 19, regenerates
with the pinned tools, compiles the changed generated modules and prerequisites,
and fails at `Opening.seat_new_spec` on 19 versus 20. A separate disposable Lean
copy removes a theorem still used by its dependent proof. Tests supplement these
proofs and are not substitutes for the live extraction or completion gate.

String parsers, CLI presentation/I/O, the observation-only bot, benchmarks and
empirical harnesses remain outside rules refinement. Existing CLI examples and
baseline performance report are preserved. No performance gain, all-Magic proof,
perfect randomness, compiler correctness or formal GUI correctness is claimed.
The first-player convention and deciding-player-only concession are explicit API
restrictions in [rules scope](rules-scope.md). Public inputs use the supported
typed constructors; arbitrary fabricated internal states are not the theorem's
reachable-state domain.

## Candidate validation

The strict registry accounts for 72 Rust symbols, 12 required rows and 198 claims,
with 31 initialized proof-dependency roots. The axiom/type audit covers 342
declarations. Proof candidate `a240e38937ef50708a802a4f3d69a5a06bd62e6e` passed
`./scripts/verify` through the required helper, including fresh extraction and
all proofs. Fresh independent review passed with no blocking findings; its stale
documentation advisory is addressed in this revision. Both disposable semantic
mutation and removed-theorem checks failed as intended on that proof candidate.

Every subsequent revision, including this documentation update, requires full
verification and fresh review again before delivery. Exact helper results,
negative-check evidence and the final candidate SHA are recorded in the
[issue workpad](https://github.com/pabloxrl/mtg-bench/issues/9#issuecomment-7667621967)
and delivered PR. Integration remains a separate controller check; no gate is
waived by registry status or by earlier evidence.

## Intrinsic-combat extension (GH-32)

The GH-32 extension's exact domain is the reviewed 22 definitions and six fixed
forty-card recipes, including all 36 ordered pairings. `Keywords` relates the
actual extracted data lookup and shared predicates to the independent intrinsic
keyword interpretation. `AttackEligibility` relates declaration-history lookup;
`FlyingLegality` relates pairwise evasion checks to actual permanent lookup.
`CombatInvariant` derives their board, ID and attacker-existence conditions from
the initialized invariant. These are not new assumptions supplied by callers.

Vigilance requires a separate not-yet-declared condition: an untapped permanent
can already be an attacker. The attack specification writes the complement of
vigilance to the selected permanent's tapped field and preserves its control
history. Haste permits a sick attacker but does not erase sickness. The combat
invariant records the corresponding tap and control-eligibility conditions.
Block menus additionally filter flying attackers by the blocker's flying/reach.
The existing ordered frames, rejection atomicity, public observations, resource
bounds and complete-declaration composition remain required proof obligations.

The tap-symbol predicate has an extracted refinement and distinguishes creatures
from noncreatures; this does not establish a playable creature activated ability.
No continuous effects, keyword grants/removals or control-change transitions are
in this stage. No theorem for these fixed definitions authorizes arbitrary
research rows or other ability programs. The GH-9 evidence above is historical;
GH-32 requires its own full verification and independent review of the final
committed revision before integration.


## Advanced combat extension (GH-33)

The new domain contains 34 definitions and nine constructors (81 ordered pairs).
An early-eligibility snapshot determines participation independently of damage
amount. The shared transition relation includes pending allocation, normal damage,
early terminal damage, early damage followed by normal choices, and automatic
normal resolution. Survivors retain historical blocked status. Each step records
all damage and lifelink gains before state-based removal and lethal-life checks.
The static graveyard grant is re-evaluated in the surviving state.

Initialized and preserved game invariants supply card, identity, assignment,
life-clock and numeric bounds. Legal target matrices have blocker and player
columns; only the player column requires trample and lethal blocker assignments.
A complete step takes at most 201 actual API actions, two steps with explicit priority passes 408, and
FinishBlocks plus completion 411. Canonical plans establish existence, while
reverse batch proofs reconstruct matrices from actual API histories. Normal-step
choices are retained after early deaths instead of assuming a fixed initial matrix.

The public-information and resource-equivalence proofs must transport both the
early snapshot and the public graveyard/Forest condition. Generic life loss remains
a separate kernel operation; simultaneous combat credits lifelink before applying
loss, with signed terminal-outcome agreement. See [checked evidence and delivery
gates](proof-combat-advanced.md). Every new candidate still requires full
verification and fresh independent review before integration.

The historical `Game::legacy_action_sequences` replay adapter is outside the
extracted transition boundary, like the deterministic bot and text parsing. It
returns candidate action sequences without mutating state; every replayed call
still runs through `Game::apply`. Historical replay translation is tested by
compatibility regressions, not claimed as a Lean refinement of the adapter.
