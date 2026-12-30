# Prove the game we actually play

## Goal and boundary

Formally verify every rules behavior necessary to play the two existing 40-card teaching decks, for all four ordered deck pairings (including mirrors). The proof must cover the actual Rust implementation used by the CLI and future policies, not a separate unconnected model. The November 6, 2026 Comprehensive Rules and `docs/rules-scope.md` define the interpretation to review.

This is a finite card pool: Forest, Plains, and the twelve existing vanilla creatures. No new cards, keywords, instants, triggers, tokens, multiplayer, sideboards or general stack engine. Prove the equivalence of the existing collapsed priority/mana choices for this pool, or repair the simplification if it loses a meaningful decision. The first-player convention and decision-maker-only concession remain explicit API restrictions. CLI formatting, operating systems, compilers, policy strength and graphical interfaces are outside the rules proof.

The foundation now adds concrete extracted catalog/deck/player properties to
`lose_life` and `lethal`; see `proof-foundation.md` and `proofs/coverage.json` for
exact statements and domains. All twelve GH-9 rows now cite initialized stage composition and explicit abstraction proofs.
Release acceptance requires full verification and fresh independent review of the exact candidate;
see [the composition audit](proof-composition.md) for precise projections and evidence. An executable model, generated Lean code, sampled simulation, or a passing test is not a refinement proof.

## What counts as complete

For states reachable from either supported deck, the shipped initialization, legal choices, action transition and observation code must refine an independently specified Lean rules model. The public action API must reject invalid actions without changing state; accepted actions must implement exactly the specified rule and preserve validity. Every complete legal choice must remain expressible through the incremental menus. Outcomes, public information, and hidden information must agree with the model.

The final proof connects initialization and each transition by induction over legal histories. Preconditions must be proved at initialization and preserved, not assumed anew at every move. Cover bounded integer safety, index safety, no Rust panic on valid API inputs, and termination of the computations used by the rules. A theorem conditional on an unproved invariant or successful execution is partial coverage, not completion.

Lean's kernel, pinned Charon/Aeneas translation and reviewed upstream standard-library models form the declared trust boundary. Do not hide game functions behind external/opaque models, manually replace generated implementations, introduce `sorry`/`admit`/project axioms, assume the desired conclusion, or exclude a reachable rule branch. Audit transitive theorem axioms, not just text. Generated outputs must come from the same Rust sources that Cargo and Bazel build.

## Delivery sequence

| Stage | Concrete result | Depends on |
| --- | --- | --- |
| 1. Extraction and state foundation | Extract the real rules call graph; define specification/state relation and exhaustive rule-to-code-to-theorem coverage registry; prove initial nontrivial catalog/player properties | Existing two primitives |
| 2. Start a game and mulligan | Deck construction, deterministic shuffle/permutation, opening hands, public declaration rounds, redraws and chosen bottom order refine the rules model | 1 |
| 3. Pay and deploy | Complete mana-payment decisions, one land per turn, casting, card-zone movement, IDs and entry flags | 2 |
| 4. Fight | Attack/block legality and expressiveness, allocation, simultaneous damage/deaths and resulting zones/life | 3 |
| 5. Advance and finish | Turn/phase order, first draw skip, untap/sickness reset, cleanup, deck-out, life loss, concession and terminal states | 4 |
| 6. Safe player interface | Legal-menu soundness/completeness, invalid-action atomicity, observation noninterference, replay determinism, independent state copies | 5 |
| 7. Compose and audit | Initialization plus every transition preserve invariants and refine the two-deck rules; no uncovered branches or hidden assumptions; release claim reviewed | 6 |

Tasks in `docs/tasks/verification-*.md` define acceptance. GitHub issue numbers and dependencies live in `symphony-queue.json`. Only the first unfinished stage whose predecessors have verified integrated receipts is released. Serial delivery keeps overlapping state/specification changes coherent. Later stages may add lemmas needed by their predecessors but must preserve proved results. Workers should report exact tool limitations with reproductions rather than quietly reducing scope.

## Rules and implementation coverage

The foundation task must turn this inventory into a machine-readable registry linking each obligation to actual Rust symbols, generated declarations, Lean theorem names, preconditions and status. Statuses distinguish planned, extracted, specification-only, and proved refinement. A whole-game claim requires every required row and the composition theorem to pass.

| Required behavior | Current Rust surface | Proof obligation |
| --- | --- | --- |
| Catalog and decks | `Card::facts`, `Card::is_land`, `Deck::cards` | Exact checked-in card facts and each supported 40-card multiset; original decks retain 16 lands/24 creatures, expanded fixtures have explicit checked counts |
| Players and representation | `Player`, `Seat`, `Permanent`, `Game` | Two players, other/index laws, conserved card multisets, unique IDs, phase/actor consistency, deck-derived bounds |
| Random initialization | `random`, `shuffle`, `Game::new` | Specified wrapping arithmetic, deterministic behavior, permutation conservation, 20 life/seven cards/33 library, no panic, explicit termination |
| London mulligans | `Keep`, `Mulligan`, `Bottom`, `advance_mulligan` | Correct public ordering, kept players leave rounds, redraw multiset, bottom counts/order, seven-mulligan bound |
| Mana and deployment | `payment`, `PlayLand`, `Cast` | Payment succeeds iff affordable, distinct untapped lands, correct colors/total, no overpayment; one land; exact zone/flag/ID changes |
| Declare combat | `Attack`, `FinishAttacks`, `Block`, `FinishBlocks` | Optional attack sets, eligible untapped nonsick attackers, untapped blockers regardless of sickness, one attack per blocker, multiple blocks, completeness of incremental choices |
| Allocate and resolve | `begin_damage`, `pending_damage`, `Assign`, `AssignPlayer`, `resolve_damage_step`, `advance_damage` | First/double-strike snapshot and surviving normal-step participants; simultaneous damage, deaths and lifelink; unordered multiple-blocker allocation, trample lethal threshold with deathtouch, blocked history, and Forest-conditioned graveyard trample; initialized and preserved two-step composition |
| Phases and cleanup | `Pass`, `Discard`, `cleanup` | Main phases and combat sequence, discard to seven before cleanup, damage removal, untap, sickness/land reset, correct next actor/draw |
| Outcomes | life/deck-out/concession branches, `outcome` | Correct winner/reason, absorbing terminal state, no post-terminal actions; nonnegative-life abstraction preserves outcomes |
| Public API | `legal_actions`, `apply`, `observe` | Sound/complete available actions, rejection atomicity including RNG, public-only observations and legal menus, no hidden hand/library/RNG leakage |
| Histories and search copies | `Game::clone`, action sequences | Same seed/decks/actions same state, deterministic branch replay; applying to a cloned state cannot alter the original or siblings |
| Whole game | `new` + `apply` + observers | All required invariants initialized/preserved; extracted implementation refines modeled traces and observations; bounds sufficient for all reachable games |

| Spell draw instruction | `execute_instruction` draw loop | Exact prescribed attempts, ordered hand/library transfer, controller binding and sticky failed-draw outcome; initialized capacity/resource conditions |
| Spell destruction scan branches | `destroy_target` | Exact legal creature removal and graveyard transfer, retained object order, global identity safety and land preservation |
| Temporary modification scan branches | `execute_instruction` modification loops | Exact per-instance changes, effective layer-6 keywords and layer-7c additions, preserved arithmetic budgets and cleanup expiration |
| Typed spell target choices and resolution filters | `filtered_target`, `program_targets_legal`, `slot_legal` | Typed announced choices and current target restrictions, distinct targets where required, all/partial disappearance and untargeted resolution |
| Typed spell program composition | `resolve_program` | Ordered shared instructions, immutable definitions, state-based actions after execution, simultaneous outcomes and preserved whole-game conditions |
| Typed spell action filtering | `program_action_legal`, `filter_spell_actions` | Actual offered actions respect typed filters; filtering preserves exact order, complete legal choices and rejection atomicity |
| Typed spell payment menu loop | `add_card_casts` spell loop | Complete ordered paid/targeted spell menu with actual explicit colored/generic pool payment and timing conditions |
| Typed activated costs and restrictions | typed preparation, validity, source restrictions | Pay costs before effects; tap/sickness/haste, affordability and immediate mana production |
| Activated source menus and payment choices | source lookup, targets, explicit mana payments | Complete reusable activation menus with atomic rejection and timing restrictions |
| Captured ability and mixed stack resolution | typed captured payload and mixed resolver | LIFO priority/response behavior; source independence; frozen targets rechecked at resolution |


| Captured self triggers and APNAP placement | `capture_trigger`, `Batch::actor`, `Batch::take`, `trigger_actions`, placement/removal actions | Event-time ownership and last-known information, controller-chosen simultaneous ordering, placement-time choices, source disappearance, complete terminating menus and preserved conditions |
| Typed token zones and fresh identities | typed token definitions, `create_tokens`, permanent/zone helpers | Exact typed objects, global fresh identities, no physical-card duplication, token disappearance outside the battlefield and initialized/preserved allocation credits |
| Persistent counters and shared continuous prevention | counter instructions, permanent characteristics, shared effects, damage resolution | Per-object +1/+1 counters, reset on new objects, selected layer-6/layer-7c ordering and prevention before damage consequences; actual composed paths and resource bounds |
| Shared expansion composition and progress | actual fourteen-recipe `new`, `apply`, menus, observation and diagnostics | Initialized and preserved expanded action/control/menu/clock conditions and resource bounds for all supported compositions; no success claim from partial components or truncation |

Card identity is conserved as a multiset even when identical copies are represented by one card enum; permanent IDs must remain unique. Validity must include combat references, assignment lengths, phase-specific action preconditions, mulligan bookkeeping and outcome consistency, not only the current runtime `check_invariants` checks.

Shuffle claims need care: prove the deterministic implementation and permutation property. A finite 64-bit seed does not generate every possible 40-card permutation uniformly. Do not claim cryptographic secrecy, ideal randomness or probabilistic fairness from those theorems. Any probabilistic idealization must be stated separately. Rejection sampling must not leave an unacknowledged termination assumption in a total-correctness claim.

Observation noninterference is observational equivalence: when two states agree on a viewer's authorized information, their current observations and menus agree. It does not assert that future draws cannot reveal previously hidden cards. Seeds/replay recordings remain omniscient debugging artifacts, excluded from policy input.

## Preserve a good game

Refactor unsupported Rust constructs only when needed for extraction; keep runtime use of the verified code explicit and preserve the CLI/API where practical. Typed errors, simple loops and owned data are reasonable choices. Do not implement a second proof-only engine. If a formal specification exposes a bug in the existing rules, fix the Rust behavior and add a focused regression before proving the corrected rule.

Run `./scripts/verify` for every candidate, keeping both Cargo and Bazel on the same sources and all previously established proofs in the gate. Retain extraction pins/hashes, theorem/axiom evidence, independent review and the verified commit. Measure representative release benchmarks after meaningful core refactors; report changes without weakening proof goals or inventing a speed threshold.

## Relationship to learning and human play

Policies can learn through self-play without search. Optional search can branch using the current cloned state; rollback/undo is an optimization, not a prerequisite. Any future search must respect hidden information rather than expose the real opponent hand or deck order. This milestone proves state-copy isolation and observation boundaries to support that later work; it does not implement MCTS, PPO, training infrastructure, model APIs or an undo UI.

Human play is currently a terminal match against a simple observation-only bot, with card names, boards, life totals, explanatory prompts and numbered legal actions. Preserve that experience through proof-driven refactors. A graphical tabletop or human analysis mode is future work.

## Sources and evidence

- Rules interpretation: `docs/rules-scope.md`, backed by https://magic.wizards.com/en/rules and its pinned November 6, 2026 text.
- Extraction workflow: https://github.com/AeneasVerif/aeneas/blob/main/documentation/getting-started.md ; use the pinned local tool revisions in `proofs/tool-pins.env`, not an unreviewed upgrade.
- Existing proof boundary: `proofs/README.md`.

## Tracked work

- [3: Extract the actual engine and establish the two-deck proof foundation](https://github.com/pabloxrl/mtg-bench/issues/3) — [verification-1-foundation.md](tasks/verification-1-foundation.md)
- [4: Prove game initialization, shuffle preservation and London mulligans](https://github.com/pabloxrl/mtg-bench/issues/4) — [verification-2-opening.md](tasks/verification-2-opening.md)
- [5: Prove mana payment, land play and creature deployment](https://github.com/pabloxrl/mtg-bench/issues/5) — [verification-3-mana.md](tasks/verification-3-mana.md)
- [6: Prove attack, block, allocation and simultaneous combat resolution](https://github.com/pabloxrl/mtg-bench/issues/6) — [verification-4-combat.md](tasks/verification-4-combat.md)
- [7: Prove turn progression, cleanup and game outcomes](https://github.com/pabloxrl/mtg-bench/issues/7) — [verification-5-turns.md](tasks/verification-5-turns.md)
- [8: Prove legal actions, rejection atomicity and player information boundaries](https://github.com/pabloxrl/mtg-bench/issues/8) — [verification-6-interface.md](tasks/verification-6-interface.md)
- [9: Compose and audit full formal verification of the two-deck ruleset](https://github.com/pabloxrl/mtg-bench/issues/9) — [verification-7-composition.md](tasks/verification-7-composition.md)

## Stage evidence

The following stage summaries record what each predecessor established at the
time. Their later-stage obligations are now composed by GH-9 below; they do not
indicate missing current registry coverage.

### GH-4 opening evidence

[Opening correspondence](proof-opening.md) maps the checked exported-root proofs
for initialization, bounded deterministic shuffle and London opening actions.
The initialized invariant implies the foundation validity predicate and is
preserved through first main. All seeds and four deck pairings are quantified;
rejection termination is proved without a randomness assumption. Whole-game
coverage and the later-stage obligations above were still open at GH-4.

### GH-5 mana and deployment evidence

[The mana proof map](proof-mana.md) describes the checked payment, both main-phase
menus, exported PlayLand/Cast correspondence and rejection, and initialized /
preserved validity and ID-capacity bound. Payment-choice equivalence is scoped
to monocolored resources derived from the conserved deck. Later stages then preserved the invariant through combat, turns and cleanup
before whole-game history composition. GH-5 alone made no whole-engine claim.

The GH-6 combat proof map is [docs/proof-combat.md](proof-combat.md). It records
constructive declaration/allocation histories over production `Game.apply`,
complete snapshot resolution and full public invariant preservation. This closes
the combat preservation component; turn/cleanup preservation and whole-game
composition were assigned to later stages. Exact candidate verification
and independent-review evidence belong in the issue workpad and PR.

### GH-7 turn and outcome evidence

[The turn proof map](proof-turns.md) records exact Pass/Discard/cleanup effects,
first-draw skip, mandatory discards, actor consistency, all concession phases,
terminal absorption and signed-life outcome equivalence. The initialized
library/turn potential is preserved through opening, deployment, combat and
cleanup, discharging turn-capacity preconditions. Interface and final whole-game
history/observation composition followed in GH-8 and GH-9.

### GH-8 player interface evidence

[The interface proof map](proof-interface.md) records total menu/API behavior,
phase/actor soundness and completeness, whole-state rejection atomicity, current
observation noninterference, total seeded replay and owned clone isolation. The
combined invariant is initialized and preserved, including opening bookkeeping.
Existing constructive complete combat-decision histories remain part of the
interface completeness evidence. Final whole-rules trace/refinement composition
and release audit were assigned to GH-9; GH-8 alone made no whole-engine claim.

## GH-9 composition and release audit

[The composition audit](proof-composition.md) records initialized all-history
refinement, exact authorized observations, explicit resource/priority and complete
decision abstractions, and signed terminal-life correspondence. All twelve
required rows pass the strict completion gate. Preconditions originate in the
actual constructor and are preserved through every typed call.

The proof candidate passed full source regeneration, every registered Lean proof,
axiom/type/dependency audits and fresh independent review. The review's stale
documentation advisory is addressed here. Any subsequent revision must repeat
both exact-candidate gates before delivery; the current receipts and SHA belong
in the issue workpad and PR. Integration is performed separately by the local
controller, never inferred from a registry status or this document.
