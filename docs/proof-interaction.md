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

`InteractionPaymentChoices.lean` checks the allocation, per-kind expansion and
completed-candidate filtering loops. `InteractionPaymentDomain.lean` initializes
and preserves affordability and capacity through the actual six-kind loop and
the exported `payments` function for generic costs at most six. Enumeration
terminates with at most 117,649 affordable candidates. This conservative bound
does not establish that the complete spell menu fits, or that every payment satisfying `Payable` appears. Soundness is established
below; completeness remains pending.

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

`InteractionPaymentConservation.lean` proves that actual per-kind payment
expansion preserves the sum of payment quantities and remaining generic budget,
under explicit affordability and capacity premises. This component result
is lifted to initialized enumeration soundness below; completeness remains open.

Conservation now extends through the actual six-kind allocation loop, retaining
affordability and the 117,649-candidate capacity bound. The completion filter
refinement in `InteractionPaymentFilter.lean` establishes exact completed-candidate
selection and their payment sum. Colored reservation initialization and payment soundness are now connected below;
enumeration completeness and game composition remain separate obligations.

`InteractionPaymentBudget.lean` initializes the colored reservation from the
actual empty pool, preserves the reservation prefix and proves that every
emitted payment spends the full colored-plus-generic cost.
`InteractionPaymentMinimum.lean` preserves every colored requirement through
the actual reservation, six-kind expansion and completion loops.
`InteractionPaymentSoundness.lean` combines these contracts: for generic costs
at most six, every emitted payment satisfies `Payable` and is accepted by the
actual `ManaPool.pay` operation. These results apply to arbitrary representable
pools. They do not yet establish enumeration completeness, uniqueness, complete
spell-menu capacity or initialized whole-game composition.
