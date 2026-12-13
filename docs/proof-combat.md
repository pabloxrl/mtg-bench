# Combat proof development (GH-6)

GH-6 is **not complete**. These modules establish correspondence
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
It does not yet establish arbitrary allocation histories or preservation of the
full public invariant across every result.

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

## Remaining acceptance

GH-6 still requires complete incremental attack sets, blocker assignments and
full allocation histories, including arbitrary overassignment distributions.
Full public validity must also be preserved across allocation and resolution,
so the established single-step statements compose for every reachable combat
history. `CombatAssignState` supplies a mathematical assignment-preservation
lemma for an unresolved state; its runtime composition remains to be completed.

Both combat rule rows remain `extracted`; individual refinement entries state
only the checked claims and their exact premises. No completed GH-6 or
whole-engine verification claim is made. The modules are included in
`./scripts/check-engine` and the transitive axiom audit; final fresh extraction,
full `./scripts/verify` and independent review are still required for delivery.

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
