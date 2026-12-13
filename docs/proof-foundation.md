# Two-deck extraction and proof foundation

> This is the historical stage proof map. References to later obligations or
> incomplete broad rows describe that stage; [GH-9 composition](proof-composition.md)
> now supplies the initialized whole-rules proofs and current release boundary.

This stage extracts the production rules used by the CLI. It does **not** prove
that all game transitions are correct. Both teaching decks and all four ordered
pairings remain the complete scope.

## Roots and inventory

`scripts/extract-engine` starts Charon at `Game::new`, `legal_actions`, `apply`,
`observe`, `actor`, `outcome`, `check_invariants`, and the derived `Game::clone`.
Their transitive call graph includes the real catalog/deck construction, seat
initialization, shuffle/RNG, card movement, payment, mulligans, combat, cleanup,
comparison/clone implementations and both kernel functions. The kernel bodies
are explicitly included, not external stubs. The needed standard-library
`Option::clone` body is also extracted.

`proofs/coverage.json` inventories 72 Rust symbols (including representation
types, constants and derived implementations) and their generated declarations,
plus all 12 rule rows from `formal-verification-plan.md`. It records the exact
13 refinement claims, specifications, input assumptions and remaining gaps.
At this foundation stage, rule rows remained `extracted`: partial theorems do not discharge an
entire rule. The checker compares this inventory with regenerated declarations
and requires every handwritten rules function to have an extracted source span.

Excluded roots are the observation-only bot, CLI, `Deck::parse`/`Card::named`
string ingestion, diagnostic formatting, test code, allocator and platform.
String parsers remain tested and unverified; they cannot create a card outside
the private closed catalog. The typed game roots, generated comparisons and
cloning are included. No reachable rules helper is declared opaque or replaced
with hand-written Lean. The registry also lists explicitly referenced upstream Lean identifiers; implicit
scalar operators and Result/loop notation belong to the same audited boundary.
Standard-library operations use the pinned upstream
Aeneas models; these models, Lean's kernel and the translation toolchain are
trusted. This is not compiler or machine-code verification, and allocation
failure/resource exhaustion is outside the functional model.

## Runtime refactors

The initial probe reproduced unsupported outer-loop continuations, higher-ranked
iterator `find` lifetimes, nested borrowed values and unavailable iterator
models. The runtime now uses indexed loops, small seat helpers, owned catalog
facts, and typed `ActionError`/`InvariantError`. Display messages and conversion
to the CLI's string errors preserve the human-facing behavior.

The production deck is a fixed list of sixteen basics and four copies of each
of six creatures. This avoids iterator adapters and keeps the finite deck proof
small. Card removal/pop preserve order using index/resize operations with
upstream models; append and clear use explicit push/new. Wrapping negation uses
`0u64.wrapping_sub(n)`. These are changes to actual runtime code, not extraction
configuration substitutes. `facts()` now returns a small copied `Facts` value;
`apply()` and `check_invariants()` return typed errors. External callers relying
on the old reference/string return types must adapt (the in-repo CLI compiles
unchanged through the provided `From<...> for String` conversions).

Lean compilation also caught a local `cards` variable shadowing the generated
module namespace and an unsupported generated `Option` discriminant comparison.
Renaming the local vector and using a small production declaration matcher
resolved them. No generated file is hand-edited. Original diagnostics remain in
local task evidence; no extraction blocker remains.

## State and specification architecture

`StateSpec.lean` defines independent natural-number seats, permanents, combat,
players, phases and outcomes. `TwoDeck.abstract` maps **every** runtime field,
including RNG and pending choices, to this vocabulary; `TwoDeck.Rel` is equality
with that abstraction. This is a representation relation, not a transition
correctness theorem.

`TwoDeck.Valid` includes per-player card multiset conservation against the
chosen deck, supported card identities, unique live IDs below `nextId`, life,
zone/counter bounds, active-player parity, phase/actor rules, mulligan counts,
kept/declaration/bottom bookkeeping, combat references and distinct attackers/
blockers, allocation lengths and power bounds, no lethal survivors, and outcome
conditions. GH-4 establishes initialization and preservation throughout opening
play; see [opening correspondence](proof-opening.md). Preservation during later
gameplay remains unproved. Future stages must establish their reachable-state
preconditions; merely assuming validity at every action is insufficient.

`Foundation.lean` proves exact extracted deck lists and their natural-number
composition, 40 cards/16 lands/24 creatures, all 14 catalog numeric facts,
names/colors, land classification, player index/other behavior and involution.
Catalog theorems quantify `Fin 14`; they make no claim for forged out-of-range
card indices. Both existing life/lethal proofs remain, with correspondence also
checked for the kernel bodies reached through the engine extraction. Tests,
benchmarks, standalone model lemmas and generated compilation do not expand
these claims.

The next stages should define independent accepted-action transitions and
observations over `TwoDeck.State`, relate them to each generated branch, then
compose initialization and invariant preservation over histories. Stage 2 owns
shuffle permutation/determinism/termination and London mulligans. Stage 3 owns
payment and deployment; stage 4 simultaneous combat; stage 5 progression and
outcomes; stage 6 sound/complete menus, atomic rejection, observations and copy
isolation. Stage 7 must compose these and audit every reachable branch. The
current extracted loops retain possible failure/divergence; compilation alone
neither rules out panic nor proves termination. Rejection-sampling termination
must be proved, not silently assumed. No probabilistic fairness is claimed.

## Reproduction and gates

Use the existing pinned tool bootstrap in `proofs/README.md`, then run
`./scripts/verify`. It builds/tests the same Rust sources with Cargo and Bazel,
checks CLI/catalog regressions, preserves kernel extraction/proofs, regenerates
the engine, compiles generated Lean and the state/foundation modules, validates
the coverage registry and audits transitive axioms of every inventoried generated
declaration and every claimed theorem. Only `propext`, `Classical.choice` and
`Quot.sound` are allowed. A theorem's checked type must mention the extracted
function claimed by its registry entry; an unrelated standalone theorem fails.

The engine source/configuration and generated LLBC/Lean are pinned by
`proofs/engine-extraction.sha256`. The gate checks hashes **before and after**
regeneration; it never silently repairs stale outputs. Intentional changes use
`./scripts/extract-engine`, review of the generated diff, explicit manifest
refresh, then full verification and fresh independent review. Kernel hashes
remain in the existing separate manifest. Negative tests reject missing rows,
missing symbols, invented theorem names, whole-rule promotion of partial proofs,
generated axioms, uninventoried runtime functions, and stale source/generated files.

Regression evidence includes vector-helper/typed-error tests, the existing
rules/replay/invariant suites, byte-identical complete CLI demos against the base
revision and measured release runs for all four pairings. See `benchmark.md` for
conditions and the limits of those measurements.
