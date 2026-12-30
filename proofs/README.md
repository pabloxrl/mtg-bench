# Formal evidence and its boundary

Current expansion scope: 60 reviewed definitions, fourteen fixed forty-card
constructors and all 196 ordered compositions. [Shared triggered effects](../docs/triggered-effects.md)
and [composition status](../docs/proof-composition.md) describe the initialized
resource, exact-action, diagnostic and progress proofs. The milestone sections below retain their
historical scope; exact-candidate verification and review remain mandatory.

`MtgSpec.lean` is a hand-written executable specification. Lean 4.36.0 checks
universal theorems for nonincreasing remaining life, zero-life exactly when damage
is sufficient, sequential damage composition, lethal damage, and nonlethal
survivors after filtering. Run `(cd proofs && lake build)`.

`generated/MtgKernel.lean` and `generated/mtg_kernel.llbc` are output from **the
actual Rust kernel**, not a manually translated model. The checked-in source is
`crates/kernel/src/lib.rs`. `Refinement.lean` relates the extracted life-loss and
lethal-damage functions to `MtgSpec`; generated files and hand-written proofs
are separate. The extraction pins are in `tool-pins.env`:

- Aeneas `b89ab1eb38812ae8d668fae9974bbb92ca3eb37f`.
- Its matching Charon `f981ec142c425fd41aa6b1087112af0cb55c9409`.
- Charon's Rust `nightly-2026-11-25`; the game builds with stable 1.98.1.
- Extraction target `aarch64-apple-darwin`, including when the host differs.
  This pins the LLBC target metadata; the kernel has no native dependencies.
  The upstream toolchain installs this target. Cross-host extraction has not
  been run locally; native Cargo/Bazel game builds remain host-specific.
- Lean 4.36.0; the Aeneas backend pins mathlib 4.36.0 and its dependency manifest.
- Build environment used OCaml 5.3.0 and Dune 3.25.0.

## Kernel milestone evidence (December 12, 2026)

Actual extraction, generated-module compilation, and both `lethal_refines` and
`lose_life_refines` passed locally. The latter explicitly proves that truncated
natural subtraction fits the generated 16-bit value. `#print axioms` records
the theorem dependencies in verification output; no `sorry`, admitted theorem,
or project-specific axiom is used. These were the first two primitive proofs.
The later GH-9 composition below extends coverage to the complete supported
rules core.

## Regenerate and check

The optional extraction toolchain is substantially heavier than the game.
Install rustup (on PATH), OPAM with an OCaml 5.3.0 switch, and GNU make (macOS:
`gmake`). Clone the pinned sources and install Aeneas's declared OCaml build
dependencies, then build:

```sh
# First run clones the pinned sources and builds Charon; if dune/dependencies
# are missing, install them as below and rerun.
./scripts/bootstrap-extraction
opam install .tools/aeneas/src --deps-only
# Activate your switch: eval "$(opam env)"
./scripts/bootstrap-extraction
(cd .tools/aeneas/backends/lean && lake exe cache get)
./scripts/check-refinement
```

`check-refinement` regenerates LLBC and Lean, checks their hashes and the Rust
source against `extraction.sha256`, builds the standalone specification
and Aeneas library, then checks the generated module and correspondence proofs.
`extract-kernel` checks both tool Git revisions before extracting. Charon uses
`--preset=aeneas --sysroot=default --targets aarch64-apple-darwin`: the ordinary pinned sysroot suffices for
these primitives, whose standard-library operations have Aeneas models. This
avoids an unnecessary Miri sysroot build; an initial default attempt warned that
Miri could not create its sandboxed cache, then successfully used this same
ordinary sysroot. No Rust source or generated declaration was substituted.

After an intentional kernel edit, run `scripts/extract-kernel`, review the
generated diff, refresh `extraction.sha256` with `shasum -a 256` over the same
three files, and rerun full verification/review. Never hand-edit generated files.

## Engine foundation (GH-3)

`generated/MtgEngine.lean` and `generated/mtg_engine.llbc` now extract the actual
production Game roots and all rules helpers, including the kernel bodies.
`Foundation.lean` checks concrete deck/catalog/player properties and retains
life/lethal correspondence. `StateSpec.lean` defines the state relation and
validity predicate. GH-4 proves initialization and preservation throughout opening play, as described below.

Run `./scripts/check-engine` for both kernel and engine extraction, compilation,
proofs, coverage and transitive axiom audits, or `./scripts/verify` for the whole
gate. Engine source/output hashes are in `engine-extraction.sha256`; the
machine-readable inventory is `coverage.json`. See
[the foundation architecture](../docs/proof-foundation.md) for precise roots,
exclusions, input domains, changed API return types, and next-stage obligations.
All twelve GH-9 rows now cite initialized composition and explicit abstraction
proofs. Exact-candidate verification and independent review remain release gates.

## Opening correspondence (GH-4)

`ShuffleBits.lean` through `OpeningExact.lean` prove total bounded shuffle,
exact ordered shuffle/constructor/redraw results and RNG state, London
declarations/redraws/bottom order, opening legal menus,
and invariant preservation for all seeds and all four deck pairings. Actual
exported `Game.new`, `Game.apply`, `Game.legal_actions` and
`Game.advance_mulligan` are connected to these results. Rejection sampling takes
at most two draws for the thresholds in scope; no randomness or termination
assumption is needed. See [the opening proof map](../docs/proof-opening.md) for
the exact theorem boundaries and inductive preconditions.

## Mana and deployment correspondence (GH-5)

`Mana.lean`, `Deployment.lean`, `DeploymentMenus.lean`, `DeploymentAPI.lean`,
`DeploymentState.lean`, `ManaChoices.lean` and `DeploymentInvariant.lean` check
total payment affordability/selection, exact tapping, both main-phase menus,
exported PlayLand/Cast effects and rejection, initialized and preserved validity,
conservation and ID capacity, and monocolored payment-choice resource equivalence.
See [the mana proof map](../docs/proof-mana.md) for precise statements and remaining
history-composition obligations. Production Rust and generated outputs are unchanged.

## What this does not prove

The combined proof set does **not** verify CLI presentation/I/O, bot quality,
graphical interfaces, compiler or machine-code execution, allocation/resource
availability, perfect randomness, or cards outside the two existing decks.
Declared trust is Lean's kernel, pinned Charon/Aeneas translation and reviewed
upstream arithmetic and owned-container models. Only `propext`,
`Classical.choice` and `Quot.sound` occur in the audited transitive logical axioms.

Whole-rules trace and observation composition are covered by GH-9 below. The
reachable-state domain starts at the typed constructor, not arbitrary fabricated
internal states. Player One starts and only the deciding player can concede.
Equal-cost land identities preserve projected menus; wasted mana compares
successful gameplay languages, not identical raw rejected calls or physical
budgets. Substeps retain visible intermediate observations. See the
[exact projection contract](../docs/proof-composition.md).

## Combat (GH-6)

The combat modules check declaration menus and effects; initialized entry and
full invariant preservation through declarations, allocations and resolution;
constructive histories for every optional attack set, legal block mapping and
full damage distribution; and whole snapshot resolution with ordered zones,
conservation and life/outcome. Histories invoke the extracted `Game.apply` at
every step. See [the combat proof map](../docs/proof-combat.md) for precise
premises, safety bounds, performance evidence and remaining project gaps.
At GH-6 the broad combat rows stayed `extracted` because they include shared
functions spanning stages. GH-9 now closes them with initialized proof roots;
the conditional stage lemmas remain retained and checked.

## Turns, cleanup and outcomes (GH-7)

`TurnSeats` through `TurnBounds` check complete cleanup effects, exported
Pass/Discard, mandatory cleanup menus, first-draw skip, concession in every
phase, terminal absorption and signed/saturated life outcome equivalence.
The initialized invariant now carries a library/turn potential preserved by
opening, deployment, all combat branches and cleanup. Public Pass/Discard derive
their integer capacity from that potential. See [the turn proof map](../docs/proof-turns.md)
for exact statements and the remaining interface/whole-history boundary.

## Player interface (GH-8)

`InterfaceClone` through `InterfaceIndices` check total ordered menus, exact
phase/actor acceptance, full-state rejection atomicity including RNG, explicit
invalid hand-index rejection, and current observation/menu noninterference.
The combined initialized invariant is preserved through every typed call;
finite seeded replay is total, and applying a cloned branch preserves original
and sibling values. The actual extracted Clone symbol is proved unconditionally.
See [the interface proof map](../docs/proof-interface.md) for precise authorized
information, whole-decision completeness, ownership assumptions and the remaining
GH-9 whole-rules trace/refinement boundary. No policy/search/UI feature is added.

## Composed rules and abstraction proofs (GH-9)

`Ruleset.checked` composes actual initialization, every finite typed history,
exact authorized observations and menus, diagnostics and every next-call effect
with preserved preconditions. No state invariant is assumed anew per move.

The [composition audit](../docs/proof-composition.md) specifies equal-payment
future equivalence, explicit floating/wasted mana, bounded quiet-priority
announcement/resolution, complete attack/block/damage choices, visible substep
boundaries and signed terminal-life correspondence. Mana waste uses successful
language inclusion, not a false assertion of equal raw menus or tapped flags.

All predecessor proofs remain checked. Kernel-inspected proof dependency chains,
independent theorem/declaration inventories and regenerated source hashes reject
coverage regressions. The default completion gate requires every rule row, then
the exact clean candidate must pass nv-symphony verification and fresh independent
review. Structural-only checking is never a release or integration receipt.

## Shared registry (GH-31)

The runtime catalog is now generated data compiled from a reviewed executable
overlay and a portable artifact; see [shared registry](../docs/shared-registry.md).
`Catalog.registry_well_formed` checks the actual extracted table's explicit
characteristics, costs and operations. At this milestone the state specification distinguished
three constructors, including the forty-card Bear Cub fixture, and preserves the
same 80-card/resource bounds. The original constructor order remains unchanged.
Ingestion is tested and validated at Rust compile time, with exact reviewed-byte
checks at the public loader; this is not a universal proof of string parsing or
arbitrary executable registries. The production generated table and all game
transitions still undergo genuine Charon/Aeneas extraction. Final release claims
require the unchanged full verification and independent review gates.

## Intrinsic combat (GH-32)

The GH-32 domain has 22 exact definitions and six fixed forty-card constructors,
covering all 36 ordered pairings. `Keywords`, `AttackEligibility` and
`FlyingLegality` refine the actual extracted intrinsic abilities and lookup
helpers. The initialized composition derives their conditions and preserves
vigilance-dependent tapping, haste control eligibility and declaration history.
The [composition extension](../docs/proof-composition.md#intrinsic-combat-extension-gh-32)
and [registry scope](../docs/shared-registry.md#intrinsic-combat-keywords-gh-32)
distinguish these supported forms from future effects and arbitrary card data.
The tap-symbol predicate is refined; no creature activated action is supplied
by this stage. All prior proof, freshness, dependency and exact-candidate delivery
gates remain mandatory.


## Advanced combat (GH-33)

The supported registry has 34 definitions and nine forty-card constructors. Shared
first/double-strike participation, per-step simultaneous ledgers, survivor pruning,
trample/deathtouch allocation, lifelink and the Forest-conditioned graveyard grant
are extracted from the actual Rust implementation. Named data constants avoid a
single oversized table elaboration; `Catalog.definition_data` binds every constant
to the executable table, and `Catalog.definition_count` binds its safe-query guard.
`RegistryData` only provides simplification attributes for those extracted data.

The complete proof graph is checked for this domain. See the
[advanced combat evidence](../docs/proof-combat-advanced.md) for the actual source,
initialized composition, axiom/dependency audits and reference discrepancies.
All prior required roots and coverage/dependency/axiom/freshness gates remain.
