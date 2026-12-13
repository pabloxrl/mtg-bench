# Local measurement — December 12, 2026

Measured on Apple M3, 24 GiB RAM, Darwin arm64. Compiler:
`rustc 1.98.1 (48a229cea 2026-09-01) (Homebrew)`, LLVM 22.1.8,
`aarch64-apple-darwin`. Cargo default release profile, no custom CPU flags.

Commands:

```sh
cargo build --release -p mtg-cli --locked
target/release/mtg-cli bench 10000 0 green white
target/release/mtg-cli bench 10000 0 white green
```

| Decks (player 1 / player 2) | Seeds | Games | Actions | Seconds | Games/s | Actions/s | Truncations | Wins (P1 / P2) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| green / white | 0–9999 | 10000 | 1395449 | 0.565380 | 17687.22 | 2468160.87 | 0 | 8136 / 1864 |
| white / green | 0–9999 | 10000 | 1365572 | 0.531058 | 18830.35 | 2571419.23 | 0 | 2848 / 7152 |

Timing uses `std::time::Instant` around the sequential game loop, excluding
compilation/process startup and including initialization, shuffles, policy,
observation/menu allocation, action validation/mutation, and invariant checks
on every step. Output is suppressed inside the loop. Each run was one sample,
with other development processes running on the host; these are observations,
not stable performance guarantees. Action counts include incremental attack,
block and one-point allocation decisions. Limit: 10000 decisions per game.

The bot keeps every opening hand, plays lands, casts the first affordable
creature, attacks with everything, and assigns blockers greedily. It is a
reproducible workload, not a competent opponent or a balance experiment. Wins
from this policy do not establish deck balance. No timing threshold gates tests.

## Foundation extraction refactor — December 13, 2026

Same host/compiler/profile and timing method as above. One sample per ordered
pairing, seeds 0–9999, 10,000-decision limit, with Lean checking and Bazel setup concurrently.
Commands: `cargo build --release -p mtg-cli --locked`, then
`target/release/mtg-cli bench 10000 0 DECK1 DECK2` for each pairing.

| Decks | Actions | Seconds | Games/s | Truncations | Wins |
| --- | ---: | ---: | ---: | ---: | --- |
| green / white | 1395449 | 0.639079 | 15647.51 | 0 | 8136 / 1864 |
| white / green | 1365572 | 0.659722 | 15157.90 | 0 | 2848 / 7152 |
| green / green | 1539432 | 0.736047 | 13586.09 | 0 | 4813 / 5187 |
| white / white | 1572052 | 0.698149 | 14323.59 | 0 | 5137 / 4863 |

Mixed-deck action counts and wins match the prior sample exactly. The new
samples are slower; concurrent proof checking and single samples preclude
attributing the difference entirely to the refactor. No speed claim or threshold.
Twenty complete `demo` outputs (seeds 0, 1, 42, 99, and u64::MAX for all four
pairings) were byte-identical to executables built from base `a1fcb82`.
