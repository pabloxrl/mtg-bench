# mtg-bench

**Small decks. Real decisions. A tiny table for learning Magic.**

The Rust rules core is **formally verified for the supported two-deck ruleset**,
including mirrors, through actual source extraction and Lean refinement proofs.
This covers finite typed API histories from initialization. Player One starts;
only the deciding player may concede. Mana/priority and incremental decisions
use the explicit [abstraction boundaries](docs/proof-composition.md).

The trust boundary includes Lean's kernel, pinned Charon/Aeneas translation and
reviewed upstream arithmetic/container models. This is not a proof of all Magic,
perfect randomness, the compiler, machine code, CLI, bot or graphical interfaces.
See [reproduction and restrictions](proofs/README.md).

Play green's **Bigger on the Inside** or white's **First to the Field** against a
simple bot. These are 40-card teaching decks: 16 basic lands and four copies of
six vanilla creatures. Both decks also work for either bot, including mirrors.

With Rust 1.98.1 installed (a `rustup` installation reads the pinned toolchain):

```sh
cargo build --workspace --locked
cargo run -p mtg-cli -- play 42 green white
```

You are player 1 and go first. Read your hand and both boards, then enter a
number from the legal-action list. Each decision explains what happens next.
Malformed input is rejected without changing the state. EOF exits cleanly as a
truncation. Swap `green white` to `white green` to try the other deck.

Watch a reproducible bot match and replay its recording:

```sh
cargo run -p mtg-cli -- demo 42 green white > match.txt
cargo run -p mtg-cli -- replay match.txt
```

Seed 42, ordered deck names, and the recorded menu choices reproduce the match.
Replay v1 is tied to this engine version; recordings are debugging artifacts
that contain information sufficient to reconstruct hidden state. Do not feed
recordings or seeds to competitive policies. The policy interface receives
only a player-specific observation. Human play prints only your hand.

## What the game supports

London mulligans with chosen bottom cards; colored/generic mana payment; one
land per turn; two main phases; summoning sickness and untapping; optional
attacks and blocks; multiple blockers; attacker-chosen damage allocation under
current rules; simultaneous deaths; cleanup discards/damage removal; deck-out;
and terminal-state enforcement. Combat choices are built incrementally, avoiding
an exponential menu of complete assignments. Each API rejection is atomic.

The [precise rules scope](docs/rules-scope.md) cites the November 6, 2026 rules,
explains collapsed priority and mana choices, and documents capacities. The
[source-backed card catalog](data/cards.json) contains facts and URLs, no art.
There are no instants, keywords, tokens, or arbitrary cards. This is **not a
general Magic rules engine**, and these decks are not tournament Constructed decks.

## Build and check

The workspace has three crates: `mtg-kernel` (small pure combat primitives),
`mtg-engine` (rules, observations, deterministic randomness), and `mtg-cli`
(terminal interaction and benchmark timing). No third-party Rust dependencies.
The example bot is a separate observation-only function, not a rules transition.

For full validation, install Python 3, Lean via elan, the pinned Rust toolchain,
and the [extraction prerequisites](proofs/README.md#regenerate-and-check), then run:

```sh
./scripts/verify
```

This runs formatting, Clippy, Cargo tests, source-catalog parity, actual CLI
smoke tests, **real Bazel Rust targets**, regenerated kernel/engine extraction,
all registered refinement proofs, strict required-rule coverage/freshness checks
and transitive axiom/dependency audits.
Bazel 8.4.2 is downloaded on first use and checked against the release checksum;
`rules_rust` 0.70.0 compiles the same Rust files with Rust 1.98.1:

```sh
./scripts/bazel test //...
./scripts/bazel run //:mtg_cli -- demo 42 white green
(cd proofs && lake build)
```

Bazel downloads require network access initially; macOS needs Xcode Command Line
Tools, Linux needs a C linker/toolchain. Download and build caches live under
`.tools/`, `target/`, and `proofs/.lake/`. They are not source files.

Tests cover rule edges, rejected-action atomicity, observation privacy,
512 seeded games with invariant checks and exact state replay, and the maximum
80-card battlefield capacity. CLI tests cover bad input, EOF, arguments, demo
reproducibility, and recording replay. A decision limit is a truncation, never
a game-rule draw.

The [proof foundation](docs/proof-foundation.md) extracts the actual rules call
graph and proves concrete catalog/deck/player properties plus the two kernel
primitives. [Opening correspondence](docs/proof-opening.md) covers initialization,
bounded deterministic shuffle and London opening actions for every seed and
both decks, including mirrors. [Whole-game composition](docs/proof-composition.md)
connects initialization, every typed action history, observations and the scoped
choice abstractions without assuming an invariant at each move.

## Measurement and proofs

```sh
cargo run --release -p mtg-cli -- bench 1000 0 green white
```

The benchmark reports elapsed monotonic time, action/game counts, throughput,
wins, and truncations. It includes policy decisions, observation construction,
validation, and invariants. See [measurement conditions](docs/benchmark.md).
There is no speed gate or claim of deck balance.

[Formal status and reproduction](proofs/README.md) separate independent Lean
specifications from genuinely extracted Rust. The composed theorem covers
initialization, accepted effects, atomic rejection, observations, preserved
bounds and computation termination for the supported typed API.

The [verification plan](docs/formal-verification-plan.md) maps all seven stages:
opening hands and mulligans, mana and deployment, combat, turns and outcomes,
the player information boundary, and final composition. Every required registry
row must pass; removing an obligation or retaining an unproved rule fails the
release gate. Fresh independent review supplements the executable checks.
Exact revision evidence is retained in the
[GH-9 workpad](https://github.com/pabloxrl/mtg-bench/issues/9#issuecomment-7667621967)
and its delivery PR. Repository integration remains a separate local gate.

## Explore the card catalog

After the rules-verification milestone, the [card-data plan](docs/card-data-plan.md)
adds versioned public card snapshots, a Parquet/DuckDB research catalog,
structured features and local text-embedding experiments using text only. Query
a dated Standard pool and compare cards with the [local similarity guide](docs/card-embeddings.md).
The [complete walkthrough](docs/research-walkthrough.md) adds a checked bridge to
the 14 supported engine cards. Full Standard gameplay remains unimplemented.

## Develop with agents

We use nv-symphony to implement scoped issues, run local checks, and obtain a fresh
independent review. The GitHub integration loop then validates the exact revision
in a separate checkout and merges automatically. CI is not the gate. Stale
candidates return to the worker for repair.

```sh
./scripts/symphony/run.sh --nv-symphony ../nv-symphony --queue symphony-queue.json --reuse-tool-cache
```

The queue releases each stage after its predecessors have locally verified
integrated evidence. For an independent task, use `--issue <number>` instead
and label that authorized issue `nv-symphony-ready`. The launcher keeps
development and integration together. See [local integration](docs/local-integration.md) for tool setup,
monitoring, acceptance changes, and retained evidence. Commits use `pabloxrl`.

This is an independent fan and research project, not affiliated with or endorsed
by Wizards of the Coast. Magic: The Gathering and card names belong to their
respective owners. No card art is included.

## Offline card research

Capture immutable, text-only Scryfall Oracle/Default source snapshots with the
[research CLI](docs/source-snapshots.md). This data package is separate from the
verified two-deck engine; importing cards does not make them playable or proved.
Parquet normalization, dated Standard observations, feature experiments and local
text embeddings are implemented as research tooling.

The [research catalog guide](docs/research-catalog.md) normalizes immutable source
snapshots into text-only Parquet cards, ordered faces, printings and dated legality
observations. Imported cards remain outside runtime support and proof coverage.

The [executable experiment walkthrough](docs/card-experiments.md) explores cards,
pinned Standard cohorts and revisions with DuckDB, then produces versioned
text/structured features and seeded identity-grouped evaluation manifests.

The [local similarity guide](docs/card-embeddings.md) adds explicit pinned CPU-model
download, resumable vectors, offline baselines and exact held-out diagnostics.
