# Formal evidence and its boundary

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

## Checked coverage (December 12, 2026)

Actual extraction, generated-module compilation, and both `lethal_refines` and
`lose_life_refines` passed locally. The latter explicitly proves that truncated
natural subtraction fits the generated 16-bit value. `#print axioms` records
the theorem dependencies in verification output; no `sorry`, admitted theorem,
or project-specific axiom is used. This is correspondence for two primitives,
not full-engine verification.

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
Ten GH-9 rows now have rooted stage-specification proofs; mana/deployment and whole
game remain unverified pending full abstraction correspondence.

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

The combined proof set does **not** verify CLI, bot, or final whole-rules trace
composition. Observation noninterference and interface safety are covered by
GH-8 below; the remaining surfaces retain tests but lack complete refinement. The proof relies on the Lean kernel,
Charon/Aeneas translation and standard-library models, and the compiler/toolchain
boundary; it is not an end-to-end machine-code proof. Full-engine refinement is
future work. The Rust engine must not be described as formally verified.

## Combat (GH-6)

The combat modules check declaration menus and effects; initialized entry and
full invariant preservation through declarations, allocations and resolution;
constructive histories for every optional attack set, legal block mapping and
full damage distribution; and whole snapshot resolution with ordered zones,
conservation and life/outcome. Histories invoke the extracted `Game.apply` at
every step. See [the combat proof map](../docs/proof-combat.md) for precise
premises, safety bounds, performance evidence and remaining project gaps.
Both broad combat registry rows remain `extracted` under the unchanged
whole-declaration policy because they include shared functions spanning stages.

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

## Composed stage histories (GH-9, release incomplete)

`Composition.lean` assembles exact accepted-action effects and atomic rejection,
then composes initialization, arbitrary finite typed histories and authorized
observations. The invariant is initialized and preserved, never supplied per
move. See [the composition audit](../docs/proof-composition.md) for precise
statements and the remaining floating-mana/priority equivalence obligations.
These gaps keep the whole-ruleset milestone incomplete and prohibit a full
formal-verification release claim. The registry retains its broad unverified rows.

The strict required-rule completion gate now deliberately makes `scripts/verify`
fail while those rows remain unproved. All registered Lean proofs and axiom/type
audits run before that final failure. Structural-only coverage checks cannot be
used as a release or integration receipt.

The resumed GH-9 work also checks `Catalog.lean`, constructor-to-branch copy
isolation, and `ManaTrace.lean`. The latter proves finite resource-event language
equality with explicit activations and mana expiration and connects single-card
payment to reachable extracted states. It does not yet establish complete
expanded-game or observation equivalence. See the composition audit above.

The subsequent GH-9 proof pass adds rooted diagnostics, public API and current
information correspondence, constructive decisions, and explicit duplicate-helper
equalities. `Priority.lean` checks quiet-window pass erasure and resource budgets.
`ManaGame.lean` and `ManaHistory.lean` check labeled explicit resource realizations
for every actual initialized history, including both observers' endpoint budgets.
The reverse full-game abstraction and observable-substep equivalence remain open.
Checked proof-term dependency witnesses and independent rule/declaration retention
now make private-helper coverage reviewable and reject coverage regressions.
