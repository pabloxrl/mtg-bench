# Combat proof development (GH-6)

GH-6 is **not complete**. These modules establish conditional correspondence
for production combat declarations and supporting loops, using the existing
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
checks the inner menu listing blockers of a selected attacker. These two inner
loop statements do not prove pending-attacker selection or Assign.

## Premises and remaining acceptance

The new phase domains explicitly assume board/card/combat/vector bounds.
They are not yet derived from initialized and preserved combat validity.
In particular, the Attack effect identifies a matching ID; deriving eligibility
of that exact permanent requires board-ID uniqueness, which the existing
`TwoDeck.Valid` predicate states but these new API theorems do not compose yet.

Remaining GH-6 work includes:

- Transfer from initialized deployment validity into combat and preservation
  through every declaration and allocation action, including unique attacks,
  blocker uniqueness and deck-derived bounds.
- Complete incremental attack sets, blocker assignments and full allocations,
  with overassignment and no blocker-order/lethal-first restriction.
- Total pending-attacker selection and the exported Assign transition.
- Whole FinishBlocks/advance_damage correspondence with the pre-resolution
  snapshot, blocked-without-blockers behavior, full blocker power, all damage
  before deaths, ordered survivor/graveyard effects and multiset conservation,
  life and outcome, and all arithmetic/reference bounds.

The registry leaves both combat rule rows `extracted`. Its individual
`proved-refinement` entries describe only the conditional statements above.
No whole-resolution, reachable-history or completed GH-6 claim is made.
`./scripts/check-engine` compiles these modules and audits their registered
roots with the prior proofs; `./scripts/verify` remains the full local gate.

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
