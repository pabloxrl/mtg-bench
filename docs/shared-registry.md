# Shared definitions and the approved registry

The engine reads card facts from an immutable generated data table. Card is a
private-index definition handle; Permanent adds an object ID, damage, counters,
typed token identity, tapped and summoning state. Ownership and zones remain
represented by the enclosing player seat. Copies in hidden piles remain
indistinguishable. The GH-37 development extension captures source identity and
controller for self-entry and self-death triggers, including source disappearance;
its release and composition boundary is described below.

`data/registry-source.json` retains the source gameplay projections and provenance.
`data/registry-reviewed.json` assigns executable operations to exact Oracle IDs and
content revisions, plus ordered forty-card deck recipes referencing those IDs.
The original source catalog and separately fetched printings are identified
explicitly. The overlay supports vanilla creatures, the nine intrinsic combat
keywords described below, intrinsic basic-land mana, and the exact typed
graveyard/Forest trample program. Arbitrary Oracle prose is rejected.

Run `./scripts/compile-registry` to compile the overlay into
`crates/engine/src/registry.tsv`, `decks.tsv` and `registry_data.rs`. The latter contains data
initializers, no per-card dispatch or implementation. To validate the same overlay
against a real normalized DuckDB/Parquet catalog, use the pinned research Python:

```sh
.artifacts/data-venv/bin/python scripts/compile-registry --catalog PATH_TO_CATALOG --check
./scripts/check-catalog
cargo test -p mtg-engine --locked
```

The Rust loader validates the portable artifact and the complete generated table
at compile time. `registry::load_reviewed(&text)` also accepts a file's contents
at runtime and rejects any byte/revision drift from the approved artifact.
`Registry::load` exposes structural parsing for static artifacts; structural
success does not permit constructing games from an arbitrary registry. No external
loader can construct a Card handle. Adding a reviewed definition changes
data and checked composition evidence, never runtime card-name dispatch.

The schema has explicit basic-land/creature types, normal layout and face zero,
optional power/toughness, Oracle identity and revision, registry revision and a
rules date. Costs have five WUBRG counters and a generic amount. Symbols such as
X, hybrid, Phyrexian, snow and colorless requirements are rejected. This stage's
executable compositions are green, white or red and mono-color: blue/black or
mixed requirements are represented by the cost parser but rejected at registry
validation. Costs total at most six, power at most five and toughness at most six;
zero-toughness creatures are rejected, never interpreted as lands. Registry bytes,
row counts, field lengths and numeric values are bounded before ingestion.

Bear Cub is a real external 2/2 vanilla creature for `{1}{G}`. The `fixture` deck
replaces the green deck's four Runeclaw Bears with four Bear Cubs: sixteen Forests
and twenty-four creatures, exactly forty cards. The original two ordered deck
lists remain unchanged. The fixture is a regression composition, not one of the
five expanded decks planned for the later milestone.

```sh
cargo run -p mtg-cli -- demo 1 fixture white
```

New recordings use `REPLAY v2` with the SHA-256 of both portable definition and
deck artifacts. A different registry
is rejected. Legacy `REPLAY v1` remains supported only for green/white decks; a
recording produced from pre-change revision bcd2af3 is retained and replayed by the
CLI gate. Original seeded action sequences are compared against that recording.

## Proof boundary

The pinned extractor cannot translate the loader's string operations or the
compiler's evaluated structured constants. It therefore extracts the actual
production generated literal table and all game transitions. Rust compile-time
validation and reproducibility tests bind that table to the portable artifact.
The parser/compiler are tested ingestion, not a proved universal interpreter.
No handwritten replacement for generated Lean is used.

The supported registry is deliberately finite and revision-bound. Catalog proofs
check exact facts/identities and explicit well-formedness of the extracted table.
The composition specification distinguishes all nine constructors and constrains
reachable card IDs to that table. Initialization, conservation, bounded resources,
observations and whole-game composition must pass for every fixture as well as both
original decks. This is not a theorem about arbitrary loaded registries, arbitrary
40-card lists, future ability programs or the entire research catalog.

The full verification and fresh independent review gate remain required before
this candidate can be advertised as refined or integrated. Differential evidence
supplements these proofs; existing terminal-state discrepancies remain visible.

The research bridge is versioned as `reviewed-registry-bridge-v2`. Original cards
retain `supported_two_deck`; Bear Cub and the combat additions are marked `supported_registry_fixture`.
Both remain distinct from dated format legality and arbitrary catalog presence.

## Intrinsic combat keywords (GH-32)

The combat expansion adds unconditional creature flying, reach, vigilance and
haste. Portable operations are canonical comma-separated keywords in that order;
repeated, unknown, conditional, triggered or activated instructions are rejected.
The reviewed compiler checks both the source keyword list and complete Oracle
text after stripping only known reminder strings. The runtime has shared typed
keyword semantics, with no card-name dispatch. Red basic mana and monocolor costs
are included for the haste fixture; blue, black and multicolor compositions remain
unsupported. All earlier bounds and normal-layout restrictions remain.

| Fixture command | Forty-card composition |
| --- | --- |
| `reach` | 16 Forest; four each Grizzly Bears, Canopy Spider, Giant Spider, Nessian Courser, Rumbling Baloth, Vastwood Gorger |
| `flying` | 16 Plains; four each Savannah Lions, Elite Vanguard, Silvercoat Lion, Traveling Philosopher, Serra Angel, Abbey Griffin |
| `haste` | 16 Mountain; 12 Raging Goblin; 12 Goblin Chariot |

These are complete mechanic fixtures, not the five final expanded decks. The
original `green`, `white` and Bear Cub `fixture` lists retain their exact order.
The seven new source records include printing identities, observed timestamps and
Oracle-content hashes. They use the bridge status `supported_registry_fixture`;
research membership or format legality cannot grant that status. The selection is for small dependency closures, not a
claim of current Standard legality or competitive balance.

Flying attackers require flying or reach blockers. Reach does not make an
attacker evasive. Blocking ignores sickness but still requires an untapped,
unused creature. Vigilant attackers remain untapped and cannot be declared twice;
declaration history is recorded separately from tapping. Haste bypasses only the
continuous-control restriction: it does not clear the stored sickness flag or
relax phases, actor selection, tapped status or one-declaration-per-combat rules.

`Keywords::tap_symbol_eligible` exposes the same restriction for tap-symbol costs,
including the distinction between creatures and noncreatures. It does not create
an activated ability, supply priority or pay other costs. No shipped creature in
this stage has an activated ability; those action forms belong to GH-36.
Control-changing and ability-granting/removing effects are not supported here.
Tests of changed characteristic inputs do not claim those effects are playable.

New v2 replays bind the expanded definition/deck fingerprint. The historical GH-31
fingerprint is accepted only with `green`, `white` and `fixture`; its complete
fixture recording is retained as a compatibility regression. The original v1
recording remains supported. A historical fingerprint cannot authorize keyword
fixtures.

The new regression set adds all 36 ordered pairings across six decks with 16 seeds
each, alternating the existing deterministic bot and random legal-action policy.
Every game must terminate without truncation, preserve invariants and rejected-call
atomicity, and replay identically. These tests supplement the required extracted
refinement and actual reference-engine gates; they do not substitute for them.


## Advanced combat fixtures (GH-33)

Shared typed operations add first strike, double strike, trample, deathtouch and
lifelink. The static `graveyard_trample_if_forest` operation may follow intrinsic
keywords. Its compiler accepts only the exact reviewed condition and effect;
changed zones, land conditions and beneficiaries are rejected. Basic-land
subtypes must match their mana color, binding the Forest condition to the actual
supported definitions. See [advanced combat](proof-combat-advanced.md) for proof
status, initialized composition and live reference boundaries.

| Fixture command | Forty-card composition |
| --- | --- |
| `strike` | 16 Plains; four each Youthful Knight, Tundra Wolves, Fencing Ace, Daybreak Chaplain, Trained Caracal, Serra Angel |
| `venom` | 16 Forest; four each Sedge Scorpion, Moss Viper, Stampeding Rhino, Brawn, Greater Basilisk, Giant Spider |
| `raptor` | 16 Mountain; 12 Ridgetop Raptor; 12 Charging Monstrosaur |

These remain mechanic fixtures, not the five final milestone decks. All six
predecessor recipes retain their order. The research bridge fixture adds exact
gameplay projections and printing identities from the retained source records;
it does not invent legality observations for these twelve additions.

## Typed spell fixtures (GH-35)

The approved overlay now has 46 definitions and eleven forty-card constructors.
The two internal recipes exercise priority/stack damage and the shared spell
programs. Island adds blue mana; the spell fixture has multiple basic-land colors.
The original nine public recipes retain their order. See [the spell map](proof-spells.md)
for real-card parameter reuse, target restrictions and supported effect ordering.
The older milestone restrictions above describe those stages rather than the
newly selected temporary changes. The research bridge labels both internal
recipes' exclusive definitions `supported_internal_fixture`; CLI parsing still
rejects their names. Exact source records, per-card gameplay hashes, the registry
fingerprint and replay identity bind the expanded definitions.

## Reusable activated fixture (GH-36)

The approved overlay now contains 52 definitions and twelve forty-card recipes.
`activated_internal` contains eight Forest, eight Island, eight Mountain, four
Llanowar Elves, four Elvish Mystic, and two each Prodigal Sorcerer, Prodigal
Pyromancer, Archivist and Azure Mage. It is an internal test/reference recipe,
not a CLI deck name. All earlier recipes retain their order.

Definitions encode typed tap and fixed mana costs, priority/sorcery timing,
zero/one-target programs and immediate mana production. The reviewed selected
pool uses priority timing. The compiler validates exact reviewed Oracle forms;
unknown, sacrifice, life, discard and variable costs fail closed. Runtime
transitions dispatch by typed operations, never these card names. See
[activated refinement](proof-activated.md) for source independence, cost/effect
separation, initialized resource conditions and release evidence boundaries.

## Triggered and shared-effect compiler boundary (GH-37)

The reviewed overlay contains 60 definitions and fourteen recipes. The compiler
validates mandatory self-entry/self-death draw-one, targeted +1/+1-counter and
selected token-creation templates, emitting shared typed instructions. It also
accepts the corresponding selected counter/token spells and Dawn Elemental's
self-prevention. Exact Oracle self-reference may use the definition's name or
`this creature`, including both `enters` and `enters the battlefield`. Optional
effects, triggers watching other objects, arbitrary token abilities and competing
replacement choices remain rejected. Changed event/effect overlays fail source
validation before artifacts are written.

`triggered_internal` contains twenty Forests and four each of Grizzly Bears,
Elvish Visionary, Feral Prowler, Ironshell Beetle and Battlegrowth.
`effects_internal` contains twelve Plains, twelve Mountains and four each of
Dawn Elemental, Doomed Traveler, Raise the Alarm and Dragon Fodder. Both are
complete forty-card fixtures, available to tests and native reference protocol 4;
they remain absent from CLI selection and earlier reference protocols. All
source records retain printing identities, observation dates and response hashes.
The original public deck menu remains unchanged.

Persistent counters are separate from temporary changes and survive cleanup.
Typed Soldier, Spirit and Goblin objects have fresh identities and independent
characteristics. Leaving the battlefield does not deposit their origin card in
a graveyard or execute its trigger. Prevention applies before damage marking,
lifelink and deathtouch bookkeeping. Captured self-triggers retain source identity,
controller and programs when the source disappears; APNAP placement and legal
target selection occur before ordinary priority resumes.

Initialized shared proofs preserve physical inventory, allocation/counter/event
credits, identities, arithmetic and protocol conditions through actual API
histories. Exact action/menu/observation, terminal diagnostic and completion
roots cover all 196 ordered recipe compositions. The old finite-card argument
is not used to bound tokens. Focused and complete-game tests cover both fixtures
against every recipe in both seats and mirrors, replay, rejection atomicity and
private information. Both real native engines execute selected cross-family
scenarios; documented terminal-state differences remain explicit. See the
[shared-effect contract](triggered-effects.md) for precise bounds and limitations.
Full local verification and independent review remain exact-candidate release
gates; these results do not authorize arbitrary imported decks or new templates.
