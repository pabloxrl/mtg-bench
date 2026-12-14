# Shared definitions and the approved registry

The engine reads card facts from an immutable generated data table. Card is a
private-index definition handle; Permanent adds an object ID, damage, tapped and
summoning state. Ownership and zones remain represented by the enclosing player
seat. Copies in hidden piles remain indistinguishable, as in the original game;
this stage does not introduce zone-change triggers or last-known information.

`data/registry-source.json` retains the source gameplay projections and provenance.
`data/registry-reviewed.json` assigns executable operations to exact Oracle IDs and
content revisions, plus ordered forty-card deck recipes referencing those IDs. The original source catalog is identified there; Bear Cub's
separate fetched printing is identified explicitly. The overlay supports only
vanilla creatures and intrinsic basic-land mana, never arbitrary Oracle prose.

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
loader can construct a Card handle. Adding a reviewed vanilla definition changes
data and checked composition evidence, never runtime card-name dispatch.

The schema has explicit basic-land/creature types, normal layout and face zero,
optional power/toughness, Oracle identity and revision, registry revision and a
rules date. Costs have five WUBRG counters and a generic amount. Symbols such as
X, hybrid, Phyrexian, snow and colorless requirements are rejected. This stage's
executable compositions remain green or white and mono-color: blue/black/red or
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
The composition specification distinguishes all three constructors and constrains
reachable card IDs to that table. Initialization, conservation, bounded resources,
observations and whole-game composition must pass for the fixture as well as both
original decks. This is not a theorem about arbitrary loaded registries, arbitrary
40-card lists, future ability programs or the entire research catalog.

The full verification and fresh independent review gate remain required before
this candidate can be advertised as refined or integrated. Differential evidence
supplements these proofs; existing terminal-state discrepancies remain visible.

The research bridge is versioned as `reviewed-registry-bridge-v2`. Original cards
retain `supported_two_deck`; Bear Cub is marked `supported_registry_fixture`.
Both remain distinct from dated format legality and arbitrary catalog presence.
