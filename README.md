# mtg-bench

Play a small game of Magic in your terminal, watch reproducible bot matches,
or explore card data locally. Two teaching decks keep the choices readable:
you can learn the turn sequence, try combat decisions and replay a match.

The Rust rules core has an explicit supported boundary: fourteen fixed forty-card
constructors, including five internal fixtures, and their 196 ordered
pairings. Genuine Charon/Aeneas extraction connects the runtime to Lean
specifications; [current proof and validation status](docs/proof-composition.md)
distinguishes checked components from release evidence. The CLI and bot remain
outside the proof. See the [spell scope](docs/proof-spells.md), [activation scope](docs/proof-activated.md), and
[shared-effect scope](docs/triggered-effects.md), and
[trust boundary and reproduction](proofs/README.md).

## Get to your first game

You need Git, **Rust 1.98.1 with Cargo**, and your platform's native linker/build
tools. A [rustup installation](https://rustup.rs/) reads the version pinned in
[rust-toolchain.toml](rust-toolchain.toml); its first use may download that toolchain.
On macOS, install Xcode Command Line Tools if needed (`xcode-select --install`).
Other platforms need their Rust native build prerequisites; the onboarding
validation recorded below covers macOS only.

```sh
git clone https://github.com/pabloxrl/mtg-bench.git
cd mtg-bench
cargo build --workspace --locked
cargo run -p mtg-cli -- decks
cargo run -p mtg-cli -- play
```

Playing needs no Python, Lean, Aeneas, Bazel, model downloads, authentication or
Symphony. There are no third-party Rust dependencies or project installers that
change global machine configuration.

Choose a deck for yourself and one for the bot; choosing the same deck twice works.
Both contain 40 cards: 16 basic lands and four copies of six creatures with no
special abilities.

| Choice | Style | Inspect every card |
| --- | --- | --- |
| `1` / `green` — Bigger on the Inside | Build toward larger creatures such as Rumbling Baloth and Vastwood Gorger. | `cargo run -p mtg-cli -- decks green` |
| `2` / `white` — First to the Field | Deploy small creatures early, starting with Savannah Lions and Elite Vanguard. | `cargo run -p mtg-cli -- decks white` |

You are Player One and go first against a simple observation-only bot. Read your
hand, life totals and both boards, then enter a numbered legal action. First,
keep your opening hand or mulligan (redraw, then put cards on the bottom).
During play, choose lands, creatures, attackers and blockers from the menus.
The bot acts automatically when it has a decision.

A real seed-42 opening, shortened to the prompts and decision menu:

```text
Choose both decks. You are Player 1; seed 42.
1. green — Bigger on the Inside: build toward larger creatures.
2. white — First to the Field: deploy small creatures early.
Each has 40 cards: 16 basic lands and 24 creatures. Mirrors are welcome.
Your deck [1/2, green/white, help, quit]: 1
Bot's deck [1/2, green/white, help, quit]: 2

REPLAY v1 42 green white

Turn 1 · Mulligan · active One · decision One
...
Next decision: Choose whether to keep. Each mulligan reduces your next hand by one.
  1. Keep this hand
  2. Mulligan: shuffle, draw seven, then choose bottom cards
  3. Concede
> 1
```

At setup, `help` lists cards and `quit` cancels. Invalid choices retry. During a
game, malformed input leaves the state unchanged; choose **Concede** to end it.
EOF (Ctrl-D on a macOS terminal) cancels setup or truncates an ongoing game;
a truncation is not a draw. Commands return status 0 on help/cancellation/EOF,
and status 2 on invalid arguments. `play --help` shows all command forms.

### Seeds and scripts

`play` uses seed **42**, so repeating the same choices reproduces the same game.
`play 7` changes the seed and still asks for both decks. To skip setup prompts:

```sh
cargo run -p mtg-cli -- play 42 green white
cargo run -p mtg-cli -- play 42 white white
```

Explicit commands still read game actions from stdin. With redirected input,
the picker reads the same two choices followed by game actions; EOF exits
without waiting for a terminal. `demo` needs no input and plays both seats:

```sh
cargo run -p mtg-cli -- demo 42 green white > match.txt
cargo run -p mtg-cli -- replay match.txt
cargo run --release -p mtg-cli -- bench 1000 0 green white
```

`demo` and `bench` require explicit seeds and both decks. Bench starts at the
given seed and increments it per game; see [measurement conditions](docs/benchmark.md).
Replay v1 uses the seed, ordered decks and numbered choices and is tied to this
engine version. Seeds and recordings can reconstruct hidden state: they are
debugging artifacts, not safe policy inputs. Human play displays only your hand;
the bot receives its own player observation, not the opponent's hidden cards.

### Setup troubleshooting

If `cargo` is missing, install Rust/Cargo and reopen your terminal so its bin
directory is on PATH. If rustup cannot download the pinned version, check network
access and `rustup toolchain list`; do not silently substitute another version.
A missing linker or SDK requires the platform build tools (on macOS, check
`xcode-select -p`). No proof or research setup is needed to fix a play-only build.

See the [onboarding validation record](docs/evidence/gh-27-onboarding.md) for the
actual clean-checkout commands, platform, cache use and observed failures. It
makes no cold-install timing or Linux/Windows validation claim.

## Scope and limits

Implemented: London mulligans with chosen bottom cards, colored/generic mana,
one land per turn, two main phases, summoning sickness, untapping, optional
attacks/blocks, multiple blockers, attacker-chosen damage allocation, simultaneous
deaths, cleanup, deck-out and terminal enforcement. Combat decisions are
incremental. Rejected API actions are atomic.

The reviewed registry contains 60 definitions and fourteen fixed forty-card recipes.
The original decks and seven public mechanic fixtures remain available. Five
internal fixtures exercise actual priority, explicit mana payments, the LIFO
stack, damage, drawing, destruction, temporary power/toughness or flying, and
reusable activated and triggered abilities, typed tokens, persistent counters,
and the selected prevention effect.
They are available to tests and reference adapters, not CLI deck selection.
First/double strike, trample, deathtouch and lifelink use shared combat semantics;
Brawn supplies a typed graveyard trample grant conditioned on a Forest.

These are teaching decks, not tournament Constructed decks. The
[precise rules scope](docs/rules-scope.md) describes response windows, targets,
continuous-effect ordering and capacity bounds. The two newest fixtures have
[explicit implementation and proof boundaries](docs/triggered-effects.md).
Arbitrary token templates and deck imports,
Standard gameplay, policy training/search and a graphical interface remain
outside this engine's supported scope.

## Explore card data

The completed research tooling provides immutable text-only Scryfall snapshots,
Parquet/DuckDB catalogs, dated legality observations, structured features,
identity-grouped evaluation splits and local text embeddings. Start with the
[research walkthrough](docs/research-walkthrough.md), which links setup and each
stage. Its checked bridge maps the reviewed engine definitions: catalog
presence or format legality never grants playable support or proof coverage.
Research dependencies and model downloads are optional and separate from play.

## Contribute or look inside

See [CONTRIBUTING](CONTRIBUTING.md) for fast feedback and the full local gate,
[architecture](docs/architecture.md) for the path from observation to action to
state, and [local integration](docs/local-integration.md) for Symphony delivery.

This independent fan and research project is not affiliated with or endorsed by
Wizards of the Coast. Magic: The Gathering and card names belong to their
respective owners. No card art is included.

The [shared registry guide](docs/shared-registry.md) describes reviewed data definitions,
the Bear Cub and combat-keyword forty-card fixtures, and replay revision compatibility.
