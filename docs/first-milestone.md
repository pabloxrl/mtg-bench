# First milestone: a tiny table, a real game

## The experience

A newcomer should be able to build with one documented command, start a match, read the board, choose numbered legal actions, and understand why a move was rejected. Include a deterministic bot-versus-bot demo, a reproducible seed, and an explanation of the next decision. Show your hand, not your opponent's. Handle EOF and malformed input gracefully.

## Two starter decks

Use 40-card teaching decks, not tournament Constructed decks. Each contains 16 basic lands and four copies of each of six creatures. These are deliberately all vanilla creatures: no rules text. Confirm printed mana costs, power/toughness, and names against authoritative card data; check in a small factual catalog with source URLs.

**Green — Bigger on the Inside:** 16 Forest; 4 each Grizzly Bears, Runeclaw Bear, Centaur Courser, Nessian Courser, Rumbling Baloth, Vastwood Gorger.

**White — First to the Field:** 16 Plains; 4 each Savannah Lions, Elite Vanguard, Silvercoat Lion, Traveling Philosopher, Pillarfield Ox, Siege Mastodon.

Green grows a larger board; white can deploy threats earlier. Balance is a question to measure, not a claim. Offer both decks to humans and bots.

## Rules contract

Two players, 20 life, seeded shuffle, seven-card opening hands, London mulligans with player-chosen bottom cards, first player skips their first draw. One land per turn. Correct colored/generic mana payment, summoning sickness, tapping/untapping, main phases, attacks, blocks, simultaneous combat damage, lethal damage/state-based actions, cleanup damage removal and discarding to seven, loss when drawing from an empty library, and terminal-state enforcement.

Support multiple blockers and the attacker choosing the legal damage allocation under the current rules (do not impose the removed blocker damage-order rule). No attack or block is mandatory. A blocked attacker stays blocked. Creatures die simultaneously. No hidden hand or library order in player observations. An invalid action must leave the entire state unchanged.

With these cards there are no instants, activated non-mana abilities, triggers, keywords, tokens, sideboards, or multiplayer. Collapse forced priority passes only where no meaningful choice exists; document that equivalence. Creature spells resolve without responses in this closed card pool. Do not claim a general Magic rules engine. Decision/turn limits are truncation, not a game-rule draw. Keep bounded memory safe for every reachable state in these decks and explain any API capacities.

Reference: https://magic.wizards.com/en/rules . Pin the rules document/date used and cite relevant rule numbers. Card facts may be sourced from Scryfall, with source URLs and no art.

## Architecture

A Rust workspace with a small rules kernel, engine library, and CLI. Use explicit state, typed actions, legal-action validation, player-specific observations, terminal outcomes, deterministic randomness, and replayable actions. Avoid exponential eager enumeration of all blocker and damage-allocation combinations; use structured choices or lazy generation. Keep the kernel extraction-friendly (simple owned data, no unsafe, no I/O). Separate efficient state mutation from human presentation.

Bazel must compile the real Rust targets, not just shell out to Cargo. Keep Cargo for an easy developer experience; add real Bazel build/test targets and pinned versions. Reserve architecture boundaries for future simulation and policy adapters without empty frameworks.

## Evidence before speed claims

Test supported rules, illegal-action atomicity, observation privacy, deterministic replay, mulligans, multi-block combat, cleanup, deck-out, and terminal behavior. Run many seeded games and check invariants. Provide a release-mode benchmark with throughput, seed range, action/game counts, compiler, host, timing method, and truncations. No arbitrary performance promises or flaky timing gates.

## Lean and Aeneas

Start with a small executable Lean specification and machine-checked invariants for the rules kernel, then extract the actual Rust kernel with Charon/Aeneas and prove a concrete correspondence theorem (e.g. combat damage/death or life loss). Pin Lean and extraction tools. Keep hand-written specifications separate from generated output. Regenerate and check proofs using a documented command. A standalone Lean theorem does not prove Rust correct.

If Aeneas cannot be installed or extract this kernel, preserve the concrete command/error and a reproducible follow-up; still deliver tested Rust and actual Lean proofs, and explicitly label the Rust refinement as unverified. Do not substitute manually translated Lean as extraction evidence. Full engine verification is a future goal, never implied by one kernel proof.

## Delivery

Local validation and fresh independent review gate each PR. Automatic integration is authorized after those checks pass for the exact revision; CI need not run. Every commit uses pabloxrl. Keep README instructions runnable and clearly distinguish completed behavior, limitations, and future work. Future phases cover richer decks, policy APIs, batch simulation, training, and broader formal refinement.
