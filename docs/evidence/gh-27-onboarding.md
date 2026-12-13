# GH-27 play-only validation

Tested December 13, 2026 on macOS 26.7.1 (25G241), Darwin arm64, with
Xcode Command Line Tools selected. Cached Homebrew Rust/Cargo 1.98.1 was used;
no Rust installation or download was timed. No Linux or Windows run is claimed.

A clean local source clone of the candidate was created with `git clone
--no-local`, with empty HOME and fresh Cargo target directories. This exercises
the documented source checkout/build path without testing GitHub availability.
PATH contained only the installed Rust toolchain, macOS `/usr/bin` and `/bin`,
and failing guard commands for Python, Bazel, Lean/lake/elan, Aeneas/Charon, OPAM,
Codex and GitHub CLI. No guard was invoked. No existing game build artifacts,
proof cache, research packages, model weights or authentication were used.

Commands run successfully in that checkout:

```sh
cargo build --workspace --locked
cargo run -p mtg-cli -- decks
cargo run -p mtg-cli -- decks green
cargo run -p mtg-cli -- decks white
cargo run -p mtg-cli -- play
cargo run -p mtg-cli -- play 42 green white
cargo run -p mtg-cli -- play 42 white green
cargo run -p mtg-cli -- play 42 green green
cargo run -p mtg-cli -- play 42 white white
cargo run -p mtg-cli -- demo 42 green white > match.txt
cargo run -p mtg-cli -- replay match.txt
cargo run --release -p mtg-cli -- bench 1000 0 green white
```

The recording was stored outside the clone to keep source status clean. Picker
input selected green/white, kept the opening hand and reached the next decision
before EOF. Explicit games reached the mulligan decision and conceded cleanly.
Demo/replay finished. The benchmark ran as a command smoke check, not a performance
comparison. Git status was clean before and after the checks.

The behavioral suite (`cargo build -p mtg-cli --locked && ./scripts/smoke-cli`)
also completed all four ordered pairings through both explicit and picker paths,
compared their game output, and replayed picker output. It covered deck counts,
help, bad names/numbers, missing arguments, EOF at either setup prompt, quit,
nondefault seed, invalid game input and EOF, concession, seed overflow and demo
reproducibility. Existing observation privacy tests remain in the engine suite.

Observed setup issue: `rustup` was absent from the initial shell PATH even though
Cargo/Rust 1.98.1 were installed and usable. Direct use of the installed pinned
Cargo toolchain worked. A rustup-managed installation instead needs its bin
directory on PATH. No play-only build or linker failure occurred; README linker
and download remedies are troubleshooting guidance, not claimed reproduced errors.

New relative documentation links and section anchors were checked against files
and headings. Full verification and independent review receipts, exact candidate
SHA and any subsequent fixes belong in the
[GH-27 workpad](https://github.com/pabloxrl/mtg-bench/issues/27#issuecomment-7681879441)
and delivery PR, rather than a self-referential committed SHA here.
