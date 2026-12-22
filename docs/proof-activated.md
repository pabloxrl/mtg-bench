# Reusable activated abilities (GH-36)

The six added definitions reuse three operation families:

| Definitions | Cost | Effect |
| --- | --- | --- |
| Llanowar Elves, Elvish Mystic | Tap | Add one green immediately |
| Prodigal Sorcerer, Prodigal Pyromancer | Tap | One damage to any target on resolution |
| Archivist | Tap | Controller draws one on resolution |
| Azure Mage | Three generic and one blue | Controller draws one on resolution |

The activated fixture has exactly 40 cards. All twelve fixed constructors and
144 ordered compositions remain within the reviewed registry boundary. No
arbitrary imported card, deck or program becomes playable through catalog presence.

`Action::Activate` names a source, explicit payment and targets. Preparation
checks validity, source tap/sickness/haste and affordability before committing
anything. A non-tap cost ignores sickness. Mana effects use the post-payment
pool and resolve immediately. Other effects capture their typed program,
controller, source identity and targets; they retain priority and permit responses.
The shared resolver rechecks target legality and executes independently of the
source's continued presence. Paid costs remain paid if targets become illegal.
Captured abilities neither move nor duplicate a physical card on resolution.

`ActivatedCosts`, `ActivatedMana`, `ActivatedExecution`, `ActivatedAnnouncement`
and `ActivatedResolveEffect` connect actual extracted operations to independent
conditions/effects. `ActivatedGlobal` initializes and preserves the continuing
state contract. Physical inventory, source identities, temporary resources,
stack potential, draw clock, live combat references and ordinary stack typing
have separate preservation proofs. Public history, exact observation, isolation,
rejection, allocation completion and mana-continuation consumers use those
conditions. There is no shadow runtime or per-move invariant assumption in the
initialized roots. Generic helper enumeration proofs do not expand the selected
zero/one-target activation pool.

Sacrifice, discard, life, variable costs and other unreviewed forms remain
rejected. The loader/compiler and source-data validation are tested boundaries;
Lean checks the actual extracted closed registry and constructors. CLI policy,
parsing, reference adapters and arbitrary future registry revisions are outside
the refinement claim. Full local verification and independent review for the
exact committed candidate, including live pinned Forge and XMage scenarios,
remain required release evidence; individual theorem checks are not that evidence.
