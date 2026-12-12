# mtg-bench

**Small decks. Real decisions. A playground for learning to play Magic.**

mtg-bench is starting with a fast Rust game engine for two deliberately simple decks: green creatures versus white creatures. Play a match, watch two policies duel, and inspect why every move is legal.

The long-term goal is a reliable environment for training policies and letting language models play against one another. The first goal is more concrete: make one small slice of Magic correct, reproducible, and fun to use.

## Under construction

This initial commit contains the development contract. The first playable engine is being built through nv-symphony. Runnable commands and measured performance will be added only once they work.

Read [the first milestone](docs/first-milestone.md) for deck lists, rules scope, architecture, and verification goals. We use Rust, a Cargo workspace, and a Bazel monorepo build. Lean describes selected rules; Aeneas is the intended bridge from Rust implementation to proofs. We do not yet claim a verified engine.

This is an independent fan and research project, not affiliated with or endorsed by Wizards of the Coast. Magic: The Gathering and card names belong to their respective owners. No card art is included.
