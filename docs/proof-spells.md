# Typed spell programs (GH-35)

The shared Rust instruction interpreter handles the selected instant/sorcery
programs. Definitions remain immutable; each permanent holds its temporary
changes separately. GH-35 introduced 46 definitions and eleven fixed forty-card constructors.
GH-36 extends the registry to 52 definitions and twelve constructors, including
`stack_internal`, `spells_internal` and `activated_internal`. Internal fixtures
are not public CLI decks.

| Shared instruction | Selected definitions and parameters |
| --- | --- |
| Damage | Shock: 2; Lightning Strike: 3; Arc Trail: 2 to its first target, then 1 to its distinct second target |
| Draw | Divination: 2; Concentrate: 3; both bind the beneficiary to the spell's controller |
| Destroy | Plummet: creature with flying; Vengeance: tapped creature |
| Temporary power/toughness | Giant Growth: +3/+3; Titanic Growth: +4/+4 |
| Temporary flying | Jump: flying; Mighty Leap: +2/+2 and flying |

Quantities, target slots and filters, announced choices, source/controller
bindings, conditions and durations are typed. The selected condition is
unconditional and the selected duration ends during cleanup. Unsupported program
forms, layouts, costs and compositions are rejected by the reviewed ingestion
boundary. A research catalog record alone does not grant playable support. Text parsing,
program construction and registry compilation remain tested ingestion boundaries;
refinement covers the exact compiled reviewed definitions and supported deck
constructors.

Casting announces targets and pays an explicit pool payment. Each resolving pass
pops one stack object. Target legality is rechecked at resolution; an object whose
required targets all disappeared has no effect, while Arc Trail retains the
instruction amount belonging to each surviving target. Untargeted draw spells
still resolve. All selected instructions finish before state-based removal;
destruction removes a legal creature directly, while marked damage is compared
with effective toughness. A failed draw remains a loss even when earlier draws
succeeded. Draw order and controller ownership are preserved.

The continuous-effect subset is explicit: intrinsic and granted keywords combine
in layer 6; temporary power/toughness additions apply in layer 7c. The selected
additions and grants commute. Cleanup removes both temporary changes and marked
damage before the next decision. Setting or switching characteristics, removing
abilities, counters, replacement effects and unsupported layer dependencies are
not approximated.

`SpellTargets`, `SpellDraw`, `SpellDestroy`, `SpellModify`, `SpellInstruction` and
`SpellProgram` refine genuine extracted runtime functions. `SpellProgramInvariant`
and `SpellProgramFrame` retain explicit ordinary-spell component conditions.
The initialized mixed-stack path uses `ActivatedResolveEffect` and the preserved
physical/resource domains described in [activated refinement](proof-activated.md). `SpellResourceHistory` derives effective combat bounds from the retained spell
inventory and actual temporary fields after every initialized typed history. `ManaColorResources` and `ManaColorOrder` retain per-color
source budgets for the mixed-color fixture; same-color offered-source witnesses
support the source-choice histories. Original monochrome guarantees remain
explicit corollaries.

The research bridge keeps these new definitions at `supported_internal_fixture`
and checks exact gameplay versions and runtime/proof revision pins. Its fixture
is a normalized projection of retained source records, not a legality observation
or a substitute for live engine testing. Rust regressions cover focused effects,
responses, atomic rejection, observations, deterministic replay and complete
games against the supported decks and mirrors. The pinned Forge/XMage campaign
checks effective power/toughness and flying alongside zones and outcomes.

See [composition status](proof-composition.md) for the current full-build and audit
boundary. Diagnostic module checks do not replace full local verification and
fresh independent review of the exact committed candidate.
