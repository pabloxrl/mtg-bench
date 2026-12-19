# Explicit interaction migration (GH-34, in progress)

The `interaction` module contains extracted priority-window and mana operations.
These are component results. `Game` now executes explicit priority, stack,
mana activation, payment and targeted damage transitions. The previous
whole-game proofs have not yet been migrated to this protocol, so this work
does not yet satisfy GH-34 or establish whole-game refinement for it.

## Checked component contracts

`InteractionPriority.lean` refines the actual Rust `PriorityWindow` operations.
Initialization gives the active player priority. Only the holder can pass or
act. Acting retains priority and breaks consecutive passes. Two consecutive
passes request one resolution for a nonempty stack or advancement for an empty
stack; the active player receives priority after resolution. The caller must
complete resolution and state-based actions before accepting another choice.
Noninstant timing requires active-player priority, an empty stack and a main
phase. Turn-based declarations remain separate from priority decisions.

`InteractionMana.lean` refines the actual Rust `ManaPool` operations. Its six
quantities represent white, blue, black, red, green and colorless. Addition
changes exactly one quantity or rejects an invalid kind or overflow. Payment
is total for all representable inputs, not merely affordable costs. A payment
is accepted exactly when it supplies each colored symbol, does not exceed any
available quantity, and pays the exact generic amount with the excess over
colored requirements. The resulting quantities conserve every unit not spent.
The operations are immutable and failed calls return no updated pool.

`InteractionManaMenu.lean` connects pool availability to the production
`Game::mana_actions` menu. It proves exact action order, membership, overflow
exclusion and total lookup of a selected source by object identifier.
`InteractionActivation.lean` proves the exact `Game::apply(ActivateMana)` result:
one mana is added, the selected land is tapped and consecutive passes reset.
Every other field, including the stack and priority holder, is preserved.
The explicit preconditions require a live game, actor-held priority, actual
menu membership, at most 40 battlefield objects, valid battlefield definitions
and unique object identifiers. Initialization and preservation of these
conditions throughout the new game protocol remain separate obligations.

`InteractionCasting.lean` checks both targeted and creature casting through
actual `Game::apply`: the selected hand card and announced targets enter the
stack, payment is committed and priority is retained. The accepted-cast
theorems require an actual legal-menu entry, bounded valid hand/stack and a
successful explicit-payment result. A separate theorem proves whole-state
rejection for any action absent from the actual menu, in any phase. Spell-menu
completeness and preservation of these preconditions remain pending.

`InteractionTargetMenu.lean` checks exact enumeration of single targets and
ordered pairs of distinct targets, preserving the supplied payment and hand
index. `InteractionTargetPool.lean` checks the production target list, its
82-entry bound and announcement legality under bounded valid battlefields and
globally unique object IDs. Resolution still requires its own legality recheck.

`InteractionPaymentChoices.lean` checks exact allocation, per-kind expansion
and completed-candidate filtering. `InteractionPaymentDomain.lean` initializes
and preserves affordability and capacity through the actual six-kind loop and
exported `payments` function for generic costs at most six. Enumeration
terminates with at most 117,649 affordable candidates.

`InteractionPaymentConservation.lean` and `InteractionPaymentFilter.lean`
preserve the total payment plus remaining budget and establish exact completion
filtering. `InteractionPaymentBudget.lean` initializes colored reservation from
the actual empty pool and proves every emitted payment spends the full cost.
`InteractionPaymentMinimum.lean` preserves every colored requirement throughout.
`InteractionPaymentSoundness.lean` combines these contracts: every emitted
payment satisfies `Payable` and is accepted by the actual `ManaPool.pay`.

`InteractionPaymentCompleteness.lean` proves reverse membership for each actual
per-kind expansion, exact completion membership, and allocation injectivity
within one candidate. `InteractionPaymentReachability.lean` and
`InteractionPaymentPrefix.lean` show each legal desired payment has an affordable
next allocation at every prefix and reaches the sixth kind.
`InteractionPaymentComplete.payments_membership_iff` connects initialized
reservation through actual enumeration and filtering: menu membership is
exactly `Payable`, for generic costs at most six and arbitrary representable
pools. Global uniqueness, complete spell-menu capacity and initialized
whole-game composition remain open. The conservative payment-count bound alone
does not establish that the complete spell menu fits.

The Lean specification uses natural-number quantities and a sum over the six
mana kinds; the Rust implementation checks symbols and accumulates the generic
remainder using a bounded loop. A preserved prefix invariant proves both
success and rejection, including late failures. `pay_accepts_iff` makes the
necessary-and-sufficient legality result explicit. No arbitrary payment order
is selected by the rules primitive.

Eight Rust regressions cover pass ownership, action interruption, timing,
color choices, exact payment, late rejection, maximal values and an exhaustive
small-budget oracle (326,592 cases). These tests supplement the universal
component proofs and do not establish whole-game or reference-engine support.

## Remaining integration obligations

- Complete refinement of runtime stack casting, combat windows, step/phase
  pool emptying, state-based actions and resolution. Migrate the obsolete
  automatic-payment and immediate-creature-entry deployment proofs.
- Complete target-resolution and internal real-card response composition
  proofs, including all-illegal and partially legal targets. Runtime scenarios
  and component proofs do not establish this composition.
- Generalize initialized invariants, observations and whole-game composition;
  update the required rule coverage without weakening prior obligations.
- Finish real Forge/XMage synchronization to the explicit choices and prove
  the migrated observations. Preserve the adapted CLI, bot, replay compatibility
  and complete-game regressions.
- Complete full exact-candidate verification, fresh independent review and a
  verified PR for the separate integration controller. Component checks are
  not a delivery receipt.

The casting-menu modules (`InteractionPaidCastMenu` through
`InteractionHandCastMenu`) refine actual payment/target enumeration, timing
filtering and hand traversal under explicit catalog and capacity bounds.
`InteractionPaymentSmall` bounds generic-cost-at-most-one enumeration by 64;
this supplies a complete per-card menu bound for the internal damage cards.
All seven modules compile against extraction. Their conditions still require
initialization and preservation in the whole-game composition.

`InteractionGameCastMenu` connects those hand contracts to actual
`Game.add_spell_actions` and `Game.priority_actions`. It preserves the input
menu, uses the actor's hand/pool, computes timing from the actual priority and
stack fields, and includes the actual target enumeration. Priority menus append
Pass and Concede after mana/cast choices. The conservative capacity bound is
17,423,402 actions, not a practical performance measurement. Battlefield/hand
bounds and supported card-index premises still need whole-game preservation.
Eight newly registered casting/menu correspondence results have standalone
axiom audits limited to propext, Classical.choice and Quot.sound.

`InteractionResolution.creature_resolves` refines actual creature resolution:
append an untapped, summoning-sick permanent with zero damage to its controller's
board, advance object identity, and preserve every other field. Catalog, ability,
capacity and identity bounds are explicit premises. Its standalone axiom audit
contains only propext, Classical.choice and Quot.sound. Targeted spell resolution
and initialized/preserved whole-game composition remain open.

`InteractionDamageResolution` checks the actual damage-spell resolver's
sequencing: ordered effects, controller graveyard insertion, both lethal-removal
passes, combat pruning, then life outcome (including simultaneous-loss draw).
Its helper success contracts are explicit premises still requiring discharge
from reachable states. Effect lemmas cover both-illegal and either partially
legal target position without redistributing damage. `InteractionStateBased`
proves actual removal preserves an already stable seat. Creature resolution
now covers every non-Damage ability branch, including keyword-bearing creatures;
legal casting, not that resolver lemma alone, excludes lands from the stack.

`InteractionPass` checks actual `Game.apply(Pass)`: the first pass preserves
zones and resources while transferring priority; the resolving pass composes
actual LIFO removal with a supplied resolver contract and then restores decision
ownership to the resulting active player. Resolver conditions, empty-stack
advancement and whole-game invariant preservation are still separate obligations.
