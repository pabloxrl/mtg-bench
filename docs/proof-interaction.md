# Explicit interaction migration (GH-34, in progress)

The `interaction` module contains extracted priority-window and mana operations.
These are component results. `Game` still uses the previous collapsed casting
and payment protocol; this work does not yet satisfy GH-34 or expand playable
cards, decks, spells or whole-game refinement. Existing coverage claims remain
scoped to the current game protocol.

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

- Wire actual shared priority and a LIFO stack into `Game`, including creature
  casting, combat windows, active/nonactive decision ownership and state-based
  actions before priority. Primitive calls alone do not accomplish this.
- Connect explicit mana activation/payment choices, step/phase emptying and
  atomic casting to actual legal menus and transitions.
- Select targets on announcement, retain object identities, and recheck them
  at resolution, including all-illegal and partially legal targets.
- Supply complete internal real-card response scenarios without expanding the
  public spell pool before its required semantics and proofs pass.
- Generalize initialized invariants, observations and whole-game composition;
  update the required rule coverage without weakening prior obligations.
- Adapt CLI, bot, replay compatibility and real Forge/XMage synchronization to
  the explicit choices; retain all previous deck and complete-game regressions.
- Complete full exact-candidate verification, fresh independent review and a
  verified PR for the separate integration controller. Component checks are
  not a delivery receipt.
