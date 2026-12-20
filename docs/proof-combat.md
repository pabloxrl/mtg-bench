# Combat proof development (GH-6)

> This is the historical stage proof map. GH-34 is migrating the whole-game
> composition to explicit priority. Current component proofs distinguish finishing
> declarations, passing priority, and resolving one damage step. The full current
> Rust refinement claim remains gated on a complete extraction/proof rebuild.


These modules establish correspondence
for production combat declarations, allocation steps and snapshot resolution, using the existing
pinned Charon/Aeneas extraction. Rust and generated implementations are unchanged.
The scope is still the two teaching decks, including mirrors.

## Checked statements

`CombatMenus.attack_menu` relates the exported legal menu in Attack to the
ordered board subsequence of nonlands that are untapped and nonsick, followed
by FinishAttacks and Concede. `attack_mem` characterizes that subsequence.
`block_menu` similarly checks every pair of an unused untapped nonland and a
declared attacker; `block_mem` characterizes those pairs. Sickness is absent
from blocking eligibility. Both menus permit finishing without another choice.
The blocker-use scan checks membership across every combat record and terminates.

`CombatAPI.attack` proves the exact exported transition: an in-range permanent
with the selected ID becomes tapped, and a fresh empty unblocked combat record
is appended. `block` proves the exact append of one blocker and one zero
assignment to the selected attacker, setting blocked to true. Both state the
ordered vector effects and frame every other game field. `finish_attacks`
checks the empty/nonempty phase split and actor transfer. `attack_illegal` and
`block_illegal` prove rejection without any game-field mutation for unavailable
actions in their respective phase domains. The existing wrong-player and
terminal precheck proofs remain applicable.

`CombatLookup` proves total permanent lookup given existence and ID uniqueness,
and total indexed attack/combat searches given a matching entry. Every returned
index is in range and has the requested ID; no successful-execution assumption
is used. `CombatAllocation.assigned_sum` checks the inner pending-damage sum,
including termination, safe indexing and nonoverflowing additions, under a
vector-length bound of 40 and natural sum bound of five. `assignment_loop`
checks the inner menu listing blockers of a selected attacker. The later modules below compose these inner statements with selection and Assign.

## Initialized declaration invariants

`CombatState` and `CombatBlocks` establish preservation of the complete
`TwoDeck.Valid` predicate and deployment ID budget. `CombatInvariant.enter_attack`
and `CombatInvariant.enter_attack_valid` connect actual Main1 Pass to Attack.
`CombatInvariant.attack_valid`, `finish_attacks_valid` and `block_valid` compose
exported transitions with those preservation results. Board-ID uniqueness
identifies the exact eligible attacking permanent; tapping excludes selecting
it again. Blockers need not be nonsick. Existing combat records survive tapping,
and declaration bounds follow from distinct attackers/blockers in the two
forty-card decks. These premises are initialized by the predecessor's opening
and deployment proofs, including mirrors.

## Allocation and whole snapshot resolution

`CombatPending.pending_checked` proves total first-incomplete selection under
that invariant. `pending_domain` also covers the internal instant after the
last point is assigned, when the public Damage-phase pending condition no
longer holds. `none_full` shows that every record with remaining blockers has
assigned exactly its attacker's full power when selection returns none.
`CombatAssignMenu.menu` checks the exported menu: every blocker of that first
attacker is a choice, independent of toughness and ordering. The blocker search
is total and in range. `CombatAssign.assign` checks the exported one-point
increment and invokes `CombatFinish.advance` on the updated structural domain.
The invariant and history results below compose this step through complete allocations.

`CombatLedger.blockers_loop` and `CombatAccumulate.accumulate` check both nested
production damage loops. The natural ledger adds each assigned amount to its
blocker and each blocker's full original power to its attacker. Player damage
sums original attacker power only for records whose `blocked` flag is false.
A blocked record with an empty blocker vector therefore cannot hit the player.
All lookup and arithmetic obligations are discharged from the derived snapshot
domain. The conservative ledger bound is 16,000 (40 records × 40 blockers ×
10 per point); player damage is at most 200. This is a safe proof bound, not a
claim that those ledger totals are reachable with unique deck creatures.

`CombatResolution.resolve` proves the complete no-pending production
`advance_damage`, not only its lethal predicate. Its `Effect` specifies the
ledger, saturated defender life, both whole-seat marking passes before either
whole-seat death pass, ordered survivors, ordered graveyard appends, life-loss
outcome, Main2, empty combat and every framed game field. `CombatMark` checks
all marking and `CombatDeaths` checks all death filtering. `CombatConservation`
proves the resulting card multiset conservation from those exact effects.
`CombatFinish.advance` covers both pending and resolving branches;
`finish_blocks` connects the exported FinishBlocks action to it.

## Preservation and complete histories

`CombatInvariant.finish_blocks_valid` and `assign_valid` preserve the complete
public invariant and ID budget for both pending and resolving results.
`CombatLandDamage` derives zero land damage from global ID uniqueness and the
nonland combat references. `CombatPostSeat` combines exact marking/death effects
with deck conservation and survivor bounds. `CombatPost` and
`CombatResolutionInvariant` lift these results to all game fields, actor, life,
outcome and capacity. The transient structural domain is needed only inside
resolution; every exported result again satisfies the full public invariant.

`CombatAttackComplete.complete` constructs every distinct optional list of
initially eligible attackers in its requested order and then FinishAttacks.
The final declared IDs are exactly the original declarations plus that list.
`CombatBlockComplete.complete` constructs every initially legal list of distinct
blockers and arbitrary attacker targets. Repeated targets give multiple blockers;
its final blocker/attacker multiset is exactly the original plus the requested
pairs. `complete_finish` includes FinishBlocks, including the empty list.

`CombatAllocationPlan.finish_complete` quantifies over any natural amount for
each attacker/blocker pair whose per-attacker sum is its full power. It
constructs FinishBlocks followed by successful Assign transitions and reaches
exactly that distribution before the proved snapshot resolution. For already
partial allocations, `complete` accepts any such target componentwise above the
current allocation. The construction repeatedly chooses a blocker below its
target; no toughness or blocker-order condition occurs. This includes arbitrary
overassignment, zero allocations to other blockers, and immediate resolution
with no blockers. The finite bound is 202 transitions including FinishBlocks;
it is conservative (at most 200 damage points arise from the deck bounds).

These histories use `CombatReach.Reach Game.apply` and
`CombatReach.Bounded Game.apply`: each recursive step directly requires a total,
successful application of the extracted production transition, and decreases a
natural bound. `reached` and `bounded_reached` establish existence of the stated
final state. This is a specification of production histories, not a second game
engine or a fixture. The input invariant is initialized by the predecessor and
preserved through entry, every declaration, every allocation and resolution.

## Registry boundary and remaining project gaps

The individual refinement claims record their exact phase and initialized-state
premises. The two broad combat registry rows retain `extracted` status because
their generated-symbol lists include shared `Game.apply` declarations spanning
other stages. The registry deliberately requires unconditional coverage of every
listed declaration before promoting a whole row. Its policy is unchanged.
The GH-6 combat obligations above are checked; whole-engine history composition,
turn/cleanup and interface proofs remain assigned to subsequent stages. No
whole-engine or machine-code verification claim is made.

`./scripts/check-engine` builds these modules after fresh pinned extraction and
runs the transitive axiom/type audit. `./scripts/verify` and the fresh independent
review remain mandatory delivery gates; exact candidate evidence is recorded in
the issue workpad and PR. Existing Rust regressions cover simultaneous deaths,
no lethal-first/order restriction, blocked-without-blockers, terminal damage,
maximum capacities and blocker eligibility. Tests supplement these proofs.

## Measurement checkpoint

On December 13, 2026, the unchanged engine was measured on the local macOS
arm64 host with stable Rust 1.98.1, the release profile, the observation-only
benchmark policy and invariant checks. Command:

```sh
cargo run --release -p mtg-cli --locked -- bench 1000 0 green white
```

Seeds 0–999 produced 1,000 completed games, 141,294 actions, wins `[806, 194]`
and no truncations. Reported monotonic time was 0.071167 seconds:
14,051.49 games/s and 1,985,391.14 actions/s. This single local measurement ran
alongside proof-development activity; it is not a speedup claim or threshold.
No runtime code, dependency or extraction pin changed.
