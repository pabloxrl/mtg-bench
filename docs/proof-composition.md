# Composed rules refinement and release audit

GH-34 migration status: the whole-engine composition claims below describe the
previously integrated GH-9/GH-33 model. They are not a current full-refinement
claim for the explicit-stack source. The migrated combat completion components
now check actual priority passes, with bounds of 408 actions from a damage
allocation decision and 411 from FinishBlocks. Their closed-decision/protocol
conditions are now initialized and preserved by the migrated interface domain;
downstream resource/observation consumers, full verification and independent review
remain required.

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
condition, rather than a caller premise. They do not complete the downstream
observation/bisimulation migration or live Forge/XMage synchronization. Those remain required before a
whole-engine refinement or release claim.

The original GH-9 milestone covered green and white teaching decks and their four
ordered pairings. The GH-33 extension covers nine fixed forty-card constructors
and all 81 ordered pairings; its [evidence and scope](proof-combat-advanced.md)
separate checked refinement from exact-candidate delivery gates. All twelve required rows retain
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
| Equal-cost basic-land identities | `ManaBisim.payment_futures`: concrete alternative payment exists; all future typed calls preserve full projected observations and identical actual menus | Equality of raw tapped-land identities |
| Floating/unused mana | `ManaExpanded` and `ManaCompact`: initialized successful gameplay languages expand/erase; independent explicit choices are available; whole structural state, rules history and authorized observations correspond | Equality of menus, rejected attempts or remaining physical budget after voluntary waste |
| Quiet priority | `Priority` and `PrioritySpell`: finite pass/activation scheduling, exact resource accounting, announcement/resolution and subsequent history correspondence | A general stack, response spells or unsupported abilities |
| Declaration/allocation substeps | `AttackBatch`, `BlockBatch`, `AllocationMatrix`, `DecisionTrace`, `Substeps`: complete-choice soundness/completeness, bounded real execution witnesses and exact boundary observations; exclusive decision ownership | Equality of each visible intermediate observation with the final decision |
| Terminal life | `TurnOutcomes.signed_life` and `TerminalLife.initialized`: signed lethal test and resulting outcome agree; positive life is exact | Preservation of negative numerical life after the terminal event |

### Mana choices, timing and waste

`ManaObservation` retains every permanent field and board order except which
interchangeable basic lands are tapped, and retains exact availability budgets.
It preserves combat menus/power, deaths, clearing, untap and affordability.
`ManaDeployment.initialized_complete` constructs every eligible equal-cost
alternative deployment, proves its capacities and downstream domain, and compares
actual menus and observations. `ManaBisim` transports this relation through every
action, phase, rejection and terminal branch, then every future typed history.

Waste requires inclusion rather than equality. `ManaOrder` proves budget
monotonicity of legality and preserves it through deployment, cleanup, combat and
decisions. `ManaOrderTrace.successful` simulates every successful continuation in
the smaller-budget state. `ManaWaste.initialized` constructs a bounded deployment
for any eligible excess-activation batch and proves all of its successful future
continuations remain expressible canonically. It does not disguise the lost cast
options as equal menus.

`ManaTrace` independently models one-land activation, floating-mana spending,
expiration, land entry and untap. `ManaHistory` ties those events to each actual
rules step. `ManaCompact` proves the unique exact canonical endpoint for every
action and initialized history, including actual observer budgets. Every explicit
activation/floating/expiration realization of those same events has the same land
counts and no larger effective budget.

`ManaExpanded` is resource instrumentation of the extracted API, not a second
handwritten game implementation. Its structural correspondence is the independent
`Composition.History`; its resource transitions are the independent `ManaTrace`
relation. Its cast-choice predicate uses explicit floating plus available mana,
not the canonical payment decision. Other legality conditions use the independent
API menu. Initialization establishes zero lands/mana; induction establishes the
domain and resource bound at every prefix. `initialized_available` proves that
every such explicit choice has both a successful actual call and a resource
continuation. Thus the successful-call conjunct of its step relation is not an
unproved restriction selecting only convenient traces.

`initialized_complete` constructs an explicit-resource realization for every
successful actual history. `initialized` erases every instrumented history to the
same complete structural state, independent rules history and exact authorized
observer. Resource timing is intentionally an overapproximation before priority
restrictions are applied: permitting extra mana activations cannot introduce an
unrepresentable gameplay continuation. The typed-API theorem separately covers
all rejected calls; waste normalization compares successful gameplay languages.

### Priority and complete decisions

`Priority` tracks the holder, consecutive passes and each player's activation
budget. Mana activation resets consecutive passes. A decreasing measure bounds
quiet windows; constructive scheduling proves equality of activation languages
after pass erasure and exact projection into explicit resources.

`PrioritySpell.decomposition` equates the independent deployment effect with
announcement followed by resolution: remove the chosen card and pay, retain the
pending card, then enter it with the specified ID and flags. No new spell is
legal with stack depth one. `PrioritySpell.initialized` connects every reachable
cast to that decomposition and every closed quiet window, including optional
mana activations. It proves the conservative 162-event bound, preserves explicit
resource accounting and composes all subsequent instrumented histories and
actual observations. This covers creature-spell resolution without responses in the closed pool.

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
