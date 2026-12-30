# From a decision to the next state

A game is a deterministic Rust state machine. `Game::new(seed, decks)` constructs
it; the seed and ordered decks determine the opening. The caller asks whose turn
it is to decide, presents that player's observation, chooses a typed action and
applies it. The same seed, decks and action history reproduce the state.

1. `Game::actor()` identifies the decision maker, which can differ from the active
   player during blocking. `Game::observe(player)` returns public boards, life,
   hand/library counts, that player's own hand and available actions.
2. The CLI turns an observation into text and maps a menu number to an `Action`.
   The example `bot(&Observation)` chooses from the same observation interface.
3. `Game::apply(player, action)` checks the caller and action, then advances the
   rules state. Invalid calls return typed errors without changing it.
4. The caller obtains a fresh observation for the next decision or reports the
   terminal outcome. The CLI also checks runtime invariants after each action.

## Source map

| Area | Entry points and responsibility |
| --- | --- |
| Kernel | [kernel/src/lib.rs](../crates/kernel/src/lib.rs): small pure life-loss and lethal-damage primitives. |
| Engine | [engine/src/lib.rs](../crates/engine/src/lib.rs): `Game`, `Observation`, `Action`, deterministic shuffle, transitions and observation-only example bot. [cards.rs](../crates/engine/src/cards.rs) provides definition handles and deck constructors; [registry.rs](../crates/engine/src/registry.rs) validates the [shared data definitions](shared-registry.md); [keywords.rs](../crates/engine/src/keywords.rs) supplies shared intrinsic combat predicates; [spells.rs](../crates/engine/src/spells.rs) supplies shared instructions and target filters; [activated.rs](../crates/engine/src/activated.rs) supplies typed costs, source eligibility and activation menus; [triggers.rs](../crates/engine/src/triggers.rs) captures self-events and supplies APNAP placement choices; [errors.rs](../crates/engine/src/errors.rs) owns typed rejection errors. |
| CLI | [cli/src/main.rs](../crates/cli/src/main.rs): argument parsing, deck listing/picker, observation rendering, human input, replay files, bot loop and benchmark clock. |
| Research | [research](../research) and its [walkthrough](research-walkthrough.md): Python snapshot/catalog/feature/embedding tools. [engine-bridge.json](../data/engine-bridge.json) explicitly maps the supported cards. Research never executes in a game transition. |
| References | [references](../references/README.md): optional pinned Java engines in separate subprocesses, privileged production Rust trace generation, explicit choices and full-state differential diagnostics. Never a policy interface or gameplay dependency. |
| Proofs | [proofs/README.md](../proofs/README.md): extraction pins, reproduction and trust boundary. [coverage.json](../proofs/coverage.json) maps runtime rules to checked theorems; [Composition.lean](../proofs/Composition.lean) connects initialized histories. |
| Symphony | [local integration](local-integration.md) and [scripts/symphony](../scripts/symphony): issue workspaces, verification, independent review and separate exact-candidate integration. Development infrastructure, not a game dependency. |

I/O, clocks, files and policy decisions stay outside rules transitions so a game
can be replayed and tested without a terminal, network or wall clock. The bot
currently lives in the engine crate as a separate function, but transitions do
not call it. Future adapters must preserve that separation. Full `Game` state,
seeds and replay artifacts are privileged debugging inputs; competitive policies
must receive observations only. The CLI's human rendering does not reveal the
bot's hand. See the [information boundary proof](proof-interface.md).

## Maintained and generated files

Rust under `crates/`, the source-backed [card facts](../data/cards.json), CLI tests
in [smoke-cli](../scripts/smoke-cli), Lean specifications and refinement proofs
outside `proofs/generated/` are maintained sources. Cargo manifests and
[BUILD.bazel](../BUILD.bazel) compile the same Rust files.

[proofs/generated](../proofs/generated) contains Charon LLBC and Aeneas Lean
output extracted from the actual Rust. Regenerate through the documented scripts;
do not edit it by hand. Hash manifests, coverage and dependency audits bind this
output and its proofs to the maintained source. Generated Lean alone is not a
refinement proof. See [whole-game composition](proof-composition.md) for precise
abstractions, restrictions and remaining trust assumptions.

Build/tool caches (`target/`, `.tools/`, `proofs/.lake/`) and research snapshots,
Parquet data and vectors are generated artifacts, not new runtime card support.
The [research guides](research-walkthrough.md) explain their versioned provenance.
