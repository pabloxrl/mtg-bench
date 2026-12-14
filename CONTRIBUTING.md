# Contributing

Start with the [play-only setup](README.md#get-to-your-first-game) and the
[source map](docs/architecture.md). Humans and agents use the same commands.
Read [AGENTS.md](AGENTS.md) for scope, commit identity and evidence requirements.

## Fast local feedback

For a Rust/CLI change:

```sh
cargo fmt --all -- --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace --locked
cargo build -p mtg-cli --locked
./scripts/smoke-cli
```

The smoke script additionally needs Python 3 and exercises the actual binary,
including deck selection, complete matches and replay. Formatting, Clippy and
Rust tests use the pinned toolchain's components. Fix formatting with
`cargo fmt --all`. Add focused behavioral coverage when behavior changes.
These checks help iteration; they do not replace the full gate.

## Full validation and delivery

```sh
./scripts/verify
```

This checks Python/research tests, formatting, Clippy, Cargo tests, catalog parity,
CLI behavior, real Bazel targets, genuine Rust extraction, Lean refinement proofs,
required coverage/freshness and transitive axiom/dependency audits. Install the
[proof prerequisites](proofs/README.md#regenerate-and-check) and
[research prerequisites](docs/research-walkthrough.md) first. Full validation also
needs Python 3.12 or newer and Lean via elan. The final live reference gate
provisions pinned XMage/Forge sources, JDK and Maven; see
[reference comparisons](references/README.md) for observed discrepancies and
the distinction between reproducing evidence and matching games. The [Bazel wrapper](scripts/bazel) downloads the
pinned, checksum-checked Bazel on first use; Cargo and Bazel build the same Rust
sources. Downloads need network access initially; ordinary verification does
not fetch live card data or models. Generated caches are ignored.

Commit a clean candidate, run the session's Symphony verification helper and
fresh independent review helper, and address findings. Any subsequent change
requires fresh evidence. Record actual commands/results, limitations and the
candidate SHA in the issue workpad and PR. The
[local integration guide](docs/local-integration.md) describes the exact revision
gate and session setup. Local checks are authoritative; no CI runner is required.
A separate controller reruns validation and integrates the reviewed candidate;
workers deliver the PR and do not merge it themselves.

Proof regeneration and research work are optional for playing, but their existing
gates remain mandatory for integration. Never hand-edit extracted sources or
weaken coverage to obtain a pass. Research catalog growth does not expand the
verified runtime ruleset.
