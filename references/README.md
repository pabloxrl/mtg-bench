# Controlled games against pinned reference engines

Normal play remains `cargo run -p mtg-cli`; it does not need Java or submodules.
For optional differential research, use Git, curl and Python 3.12 or newer:

```sh
./scripts/reference-setup --build
./scripts/reference-compare
```

The second command runs production Rust, XMage and Forge for all four ordered
teaching-deck pairings. **It currently exits 1 because the engines disagree on
terminal debug state.** This is a result, not a matching-game claim. Full inputs,
stdout, stderr and first-divergence reports are in ignored `.artifacts/references/`.
Every report includes source commits, upstream URLs and adapter source hashes.
Reference inputs contain choices, never expected states.

To rerun the complete regression gate, including targeted games, twice and test
a deliberate comparison mutation:

```sh
./scripts/reference-validation --setup
```

This gate checks that live executions reproduce the explicitly recorded
[receipts](receipts.json), including the **known terminal discrepancies** below. It does not relabel those results as matches.
Unsupported comparisons, operational errors, changed discrepancies, missing checkpoints/coverage and
nonreproducible results fail. There is no automatic baseline-update option.
The ordinary comparison command remains nonzero on any divergence or unsupported
comparison. Full `scripts/verify` invokes the live gate, so Cargo/unit tests alone
cannot qualify a delivery. An isolated integration clone provisions its own
pinned optional tools/sources through the same setup command.

## Real execution and licensing

Source pins, tool URLs/checksums and licenses are in [pins.json](pins.json) and
[third_party/README.md](../third_party/README.md). Java sources live separately
under `xmage/` (MIT) and `forge/` (GPL-3.0-or-later). Each runs in a separate JVM.
XMage uses an explicit [rules-date patch](xmage/patches/README.md) with a pinned
hash, compiled from a temporary source copy; the submodule stays clean. Generated classes, Maven
artifacts, histories and diagnostic traces stay untracked. Sparse checkouts omit
media. No GUI, artwork fetch, screenshot or image model is used.

XMage uses `TwoPlayerDuel`, its normal turn loop, `PlayerImpl.playLand/cast`, mana
activation and combat declarations. Its `StubPlayer` supplies scripted choices;
serializable player copies preserve native rollback behavior. Synthetic default
`UserData` enables rollback; it contains no local user/account data. Explicit
priority scenarios disable automatic payment. The `playMana` callback unlocks
one native mana-pool unit at a time, following the prescribed six-color payment
and satisfying colored costs before generic costs. Native payment consumes each
unit; the adapter checks the resulting pool delta. Legacy scenarios activate
precisely the prescribed land IDs. Critical engine logs
are failures, including XMage's technical/random-winner error recovery.

Forge uses `GameAction.startGame`, the native phase loop, `PlaySpellAbility`,
native costs/mana pools and `Combat`. Its controller rejects unhandled choices.
`cheatShuffle`, an existing test seam, returns the exact prescribed permutation
before native shuffle triggers and drawing. The normal upstream shuffle output
is replaced only at that explicit randomness boundary, never to repair a
comparison. Card definitions come from pinned upstream text scripts; types and
localization use pinned text resources. No AI policy chooses reference actions.

## Version-one protocol and identities

Each JSON scenario specifies version, name/kind, initial player/life, two complete
top-first library permutations, a map of stable copy IDs to supported card names,
and semantic actions. The current Rust constructor supports player 0 starting,
20 life and the existing 40-card teaching decks. Unsupported constructor values,
cards, deck multisets, duplicate/unknown IDs, payments and permutations fail
validation. All nine suite entries are **complete-game action traces** generated
from the initialized production Rust engine; none are injected-state fixtures.

Every copy receives `p<seat>c<ordinal>` once at the opening. The wrapper carries
IDs through observed moves; it never rematches battlefield objects by name.
Rust's private piles store indistinguishable `Card` values, so duplicate copies
are initially labeled deterministically, then tracked through zone changes.
At a shuffle, identical Rust values admit multiple equivalent physical-copy
permutations; one deterministic bijection is explicitly supplied to both
references. XMage UUIDs and Forge integer IDs map back to those stable IDs.
Unknown native objects fail. Library order is never inferred from a shared seed.

Actions relay Keep/Mulligan/Bottom, PlayLand/Cast, Pass, incremental
Attack/FinishAttacks, Block/FinishBlocks, per-point Assign and Discard. Casts
carry exact payment-land IDs observed from the actual Rust transition. Negative
probes carry `expect: rejected` and require unchanged observed state. Reference
engines perform casting, payment, damage, death, untap, cleanup and winning;
adapters do not implement those rules. The production example bot (or documented
targeted choice strategy) creates one stream that both references replay.

The Rust example calls `Game::new`, `Game::apply`, observations and invariant
checks. Its privileged `Debug` snapshots are parsed strictly: representation
changes fail. Neither this producer nor the full-state protocol is a policy or
player interface. Normal CLI observations remain unchanged.

## Synchronized checkpoints and normalization

Compare the opening; every stable main-phase state after land/spell/rejection;
complete attacker declarations; complete blocker declarations before damage
choices; the next stable state after damage/cleanup; and terminal state. The
runner requires every such checkpoint from each completed reference. Incremental
menu selections are buffered into native declaration/allocation callbacks, not
invented priority windows. Single-blocker allocation without trample is forced by native rules;
multiple-blocker and trample player amounts are relayed exactly. Bottom actions list the deepest
card first, as the Rust menu does. Native repeated append-to-bottom callbacks
receive that batch in reverse, preserving the identical chosen final library
order; completed bottom batches are compared, not partial ordering menus. Native spell resolution and empty
priority passes complete before main-phase snapshots.

Compared fields: turn, phase, active/deciding player, both life totals, every
hand/library/graveyard identity and count, battlefield identities, tapped flags,
creature summoning eligibility, marked damage, attacker/blocker relationships,
blocked status and terminal winner/reason. Full fields are compared before the
first reported difference; full raw snapshots remain available afterward.
Winner/reason differences are retained independently in every result and receipt,
so a state discrepancy cannot mask a changed terminal outcome.

- Library order is exact, top first. Hand and graveyard IDs are sorted because
  their ordering has no rules effect in this supported pool; choices refer
  to copies, not display indices. Future graveyard-order mechanics require a
  new normalization contract. Battlefield/combat presentation order is similarly
  canonicalized, preserving all identities and relationships.
- Basic lands' creature-sickness flag is false: they never become creatures here
  and their mana abilities have no creature summoning restriction. Creature
  eligibility remains compared. Raw flags are retained.
- Signed reference life totals saturate at zero under the existing documented
  Rust terminal-life abstraction. Raw signed totals remain in diagnostics.
- Native first/second main map to Main1/Main2; post-attack choice to Block;
  post-block choice to Damage. The deciding player is the defender in Block and
  the active player in Damage/main, under the documented collapsed priority
  abstraction. Opening native turn zero maps to Rust's initialized turn one.
  A terminal damage/draw maps to the Rust atomic transition's Main2/Main1;
  native phase names remain in raw output. **Terminal zones/combat are not erased
  to make them agree.**

Forge performs a prescribed player's redraw/bottom during its declaration loop;
Rust batches both declarations before redraws. We compare the completed opening,
not reference-only transient declaration order, while relaying the predetermined
choices. This does not claim policy-information equivalence for arbitrary live
mulligan strategies. The pinned upstream XMage bottom timing is a semantic difference, addressed by
the explicit rules-date patch below.

## Scenarios and observed differences

[suite.json](suite.json) defines four ordered seed-1 bot games plus targeted
complete green/white games: rejection probes, distributed damage, passive
cleanup/deck-out, and one/two successive mulligans. Coverage is measured from actual Rust transitions,
not inferred from names. Receipts cover explicit colored payment, land-limit and
unaffordable-cast rejection, sickness/untap, multiple blockers/distributed damage,
simultaneous creature deaths, damage cleanup, discards, lethal and deck-out.

The passive game matches all synchronized fields and terminal outcome. The
combat games reach the same winner but differ in terminal debug state: references
retain combat relationships and, where lethal player damage coincides with lethal
creature damage, a creature that Rust has already moved to its graveyard. XMage
is captured before `leave()` clears the loser's zones; Forge is captured at native
game termination. No state is rewritten to conceal the difference.

The repository's [November 6, 2026 rules contract](../docs/rules-scope.md) follows
CR 103.5's redraw-then-bottom-before-the-next-declaration sequence. Pinned upstream
XMage's `LondonMulligan.java` explicitly documents bottoming only when keeping
to follow digital-product practice. The [MIT rules-date patch](xmage/patches/README.md)
moves its native bottoming operation after each redraw. Both reference engines
now execute the complete one- and two-mulligan scenarios; every report includes
the patch identity. This is patched-XMage evidence, not a claim that unmodified
upstream follows this rules date. Revisit the patch on any source upgrade.

For combat revision reconciliation, CR 510.1c allows arbitrary division among
multiple blockers. Pinned XMage `CombatGroup.blockerDamage` uses per-blocker
minimum zero; Forge's current non-legacy assignment path accepts the same supplied
split. The targeted `spread` game actually allocates to multiple blockers without
requiring the first to receive lethal damage. The old lethal-first rule is not
silently imposed. Fixed names resolve to pinned upstream vanilla definitions;
source upgrades require rerunning catalog checks and this complete suite.

The terminal difference concerns the boundary between immediate game termination
(CR 104.1) and simultaneous state-based actions (CR 704.3), plus retained debug
combat data. It is preserved for triage, not resolved by majority vote or a claim
that the reference engines prove Rust wrong. Official dated rules source:
[Wizards Comprehensive Rules](https://media.wizards.com/2026/downloads/MagicCompRules%2020261106.txt).

## Evidence and future decks

`reference-compare --pairing green-white --strategy passive --mutate forge`
executes all engines, then deliberately alters the first observed Forge life
total. It exits nonzero and reports scenario, action prefix, checkpoint, differing
field and all engine/adapter identities. Validation reruns restore ordinary
results. The mutation is never applied to expected data or upstream engine state.

Small portable receipts are checked in; large raw traces/build outputs are not.
A changed receipt requires investigation, explicit source changes and independent
review; it is not automatically accepted. Passing the regression gate means
**the live evidence was reproduced**, not that divergent games match. Unsupported comparisons fail this gate.
Formal Rust-to-Lean extraction and proofs remain separate mandatory gates.

Future decks must extend relevant scenarios, mapping/normalization and live
regressions alongside Rust tests and actual Rust-to-Lean proofs required by
AGENTS.md. Differential testing supplements formal refinement. Even unanimous
agreement is evidence, not proof of compliance with every official rule.

## Shared-registry fixture (GH-31)

The suite adds the five ordered pairings involving `fixture`, the forty-card
green regression deck whose four Runeclaw Bears become four externally sourced
Bear Cubs. All nine ordered pairings of green, white and fixture are exercised.
The original nine scenario receipts are byte-for-byte unchanged as JSON values.
The five added games complete in both real pinned engines, with no reference
errors or winner/reason disagreement. Every sampled pre-terminal checkpoint
agrees. The same terminal-debug-state discrepancy described above remains:
references retain combat relationships and a lethally damaged creature while
Rust has already removed it. These are retained discrepancies, not matching-game
claims; `reference-compare` exits nonzero for them.

| Pairing | Actions | Sampled checkpoints per reference | Winner |
| --- | ---: | ---: | --- |
| green–fixture | 124 | 88 | first player |
| white–fixture | 148 | 104 | second player |
| fixture–green | 124 | 88 | first player |
| fixture–white | 130 | 92 | first player |
| fixture–fixture | 124 | 88 | first player |

All use seed 1 and the existing explicit semantic-choice relay. The extended
fourteen-scenario validation still repeats executions and deliberately mutates
an otherwise matching passive game. This adds a data-reuse regression; it does
not replace the stronger mechanic/pool audit planned for the final expansion.

## Intrinsic combat fixtures (GH-32)

The `flying`, `reach` and `haste` forty-card fixtures use the same reviewed recipe
artifact as the Rust constructor. The protocol validates those exact multisets;
research catalog presence never adds a permissible deck. XMage's adapter maps the
seven new real definitions to pinned native card classes; Forge loads its native
card scripts. Neither adapter implements keyword rules itself.

The scenarios include flying/vigilance attacks, reach blocking flying, flying
blocking flying, ground creatures blocking reach attackers, haste attacks before
the next untap, mirrors and the original white opponent in both seats.
`combat-probes` additionally attempts a sick nonhaste attack and a ground block
against flying. Both references query their native legality APIs and assert that
the full native state is unchanged. An engine that skips attacker selection when
no creature can attack still runs the native query before synchronizing the empty
declaration. A skipped callback is not treated as a successful probe.

The protocol's historical `summoning_sick` field records missing continuous-control
history, not effective eligibility after haste. XMage supplies
`!wasControlledFromStartOfControllerTurn()` and Forge supplies
`isFirstTurnControlled()`. Using their haste-aware `hasSummoningSickness()` or
`isSick()` queries would incorrectly erase this distinction. Land-only sickness
is normalized as before, now including Mountain. These are native observations;
the adapters do not infer control history from expected Rust checkpoints.

Known terminal checkpoints retain differences in combat cleanup, deaths or life
representation. They must remain visible in reviewed receipts. Agreement of
outcomes and preterminal checkpoints is separate from a fully matching game.

The nine added scenarios preserve the earlier fourteen receipts and expand the
suite to 23 cases. Eight complete bot games cover `flying-reach` (seeds 1, 2, 6),
`flying-flying`, `haste-white`, `white-haste`, `haste-haste` and `reach-flying`
(seed 1 for the latter five). The ninth is `flying-reach`, seed 6, with
`combat-probes`. Each required keyword interaction and both rejection probes
have explicit coverage tags checked by the live validation gate.

## Advanced combat campaign (GH-33)

The expanded suite has 48 complete-game scenarios: all 23 predecessor cases,
all nine ordered pairings of `strike`, `venom` and `raptor`, each of these fixtures
against both original decks in both seat orders, and four additional fixed seeds
covering the two-step boundaries. Runtime regressions separately exercise all
81 ordered pairings of the nine constructors with eight seeds each. These are
coverage strategies, not claims that testing proves arbitrary games.

The advanced adapters relay blocker and player allocations separately for the
early and normal damage steps. They sample native state before each requested
allocation step, including the state after early damage and state-based actions.
They use native trample/deathtouch and lethal-damage queries to check supplied
allocations. Native engine transitions execute damage, lifelink, deaths and the
Forest-conditioned graveyard grant; expected Rust checkpoints are never supplied
to the reference processes.

The first expanded live campaign executed all 48 scenarios with both pinned
engines, producing 9,122 sampled checkpoints. Every sampled pre-terminal state
and every winner/reason agrees. The passive scenario matches completely; all
47 combat scenarios retain an explicit terminal-debug-state divergence. No life
total divergence was observed. The 23 predecessor scenarios retain exactly their
previous outcome, status and terminal discrepancy fields. Per-step input metadata
changes action-prefix hashes, and sampling before damage changes checkpoint
counts; those protocol/evidence differences must be reviewed when recording the
new receipts. This campaign does not replace full verification or independent
review of the final candidate.

`strike-venom`, seed 1, and `venom-venom`, seed 3, exercise deathtouch plus trample
through multiple blockers using actual Greater Basilisk and Brawn definitions.
`strike-strike`, seeds 0, 2 and 3, exercise early lethal termination, surviving
normal-step allocation, blocked double strikers after blocker removal and
lifelink interactions. Required coverage labels are computed from the actual
Rust action/state trace and checked by `reference-validation`.

The rules contract remains November 6, 2026. Forge explicitly disables its legacy
damage-order option; pinned XMage uses unordered per-blocker allocation. Both
therefore follow the post-November-2024 CR 510.1c model. Their native lethal and
trample checks are retained. The existing London-mulligan patch and terminal
CR 104.1/704.3 discrepancy remain disclosed above. Pinned Brawn data may say
“Brawn” or `CARDNAME` where the imported Oracle revision says “this card”; these
are self-references with the same graveyard/Forest condition, not different
combat semantics.


The working-tree `./scripts/reference-validation` run subsequently passed both
complete repetitions, detected the deliberate Forge first-checkpoint mutation,
and reproduced the ordinary passive match after restoration. Final delivery still
requires the same gate on the exact committed candidate through `./scripts/verify`.

## Explicit priority campaign (GH-34, in progress)

Protocol v2 relays each priority pass, immediate mana activation, six-color
payment and cast-time target choice to the native engines. Stack snapshots
include controller and target identities; snapshots also retain both mana pools
and the native priority holder. Empty combat declarations retain their response
windows. The adapters must not request another scripted allocation after the
last action: a native combat-damage callback can still occur while executing
that final action.

A fresh `green-white`, seed 1, passive run matches both engines with this
protocol. The internal stack seed 3 target scenario has an explicit terminal
zone discrepancy: Arc Trail simultaneously deals lethal player damage and
lethal damage to Ridgetop Raptor. Both native terminal snapshots retain the
Raptor with one damage, whereas Rust performs its lethal-creature removal in
the same state-based check. Forge's `GameAction.checkStateEffects` checks game
over before processing creature deaths; XMage's `GameImpl.checkStateBasedActions`
processes losing players before creature deaths, and the adapter snapshots on
`leave`. This difference remains observable; the comparator does not move the
creature or suppress the board/graveyard mismatch. It is not evidence of full
agreement. Full campaign results and final candidate verification are pending.

The initial v2 campaign completed all 50 scenarios against both engines: 48,540
sampled checkpoints, matching outcomes throughout, and every required coverage
label present. The passive case matches both engines; the other 98 executions
have only terminal discrepancies. Identity-based inspection finds 52 retained
native terminal creatures across those runs, all already in Rust graveyards;
common battlefield objects agree in card identity, tapping, damage and sickness.
The remaining differences are terminal combat and phase. Receipts retain all
these differences explicitly. Repeated execution and mutation detection remain
required by `reference-validation`, followed by exact-candidate verification.

Native source overlays now also retain combat-damage priority with no assigned
damage and decide skipped damage steps at the declare-blockers boundary. See
the Forge patch README and XMage second-damage-priority note for rules rationale
and licenses. The strike mirror and combat rejection probes execute live native
choices; expected Rust snapshots never enter the native decision loops.

The full v2 `./scripts/reference-validation` subsequently passed: two complete
50-scenario runs reproduced the receipts, the deliberate first-checkpoint life
mutation was detected only in Forge, and the final unmodified passive rerun
matched both engines again. This validates reproducibility and detection, not
absence of the documented terminal differences. Exact-candidate integration
still requires full verification and independent review.

### Temporary spell fixture

The 40-card `spells_internal` mirror uses the actual runtime's observed effective
power, toughness and flying in trace version 2. Both adapters read these values
from their native permanents; they do not calculate expected spell effects.
Seed 1 exercises both draw quantities, both destruction filters, all three
stat changes, flying grants and cleanup expiration across 940 actions. Both
engines agree at all 885 sampled pre-terminal checkpoints and on the winner.
At checkpoint 940, each retains one combat entry and `AfterDamage`, whereas
Rust clears combat and reports `Main2`. The receipt preserves this discrepancy;
it does not claim a matching terminal state.

Adding characteristic observations also exposes 126 additional fields in 13
existing terminal discrepancies (counting both engines). In every added field,
the positional board comparison is comparing different physical card IDs after
the already recorded terminal removal difference. Every previous receipt field,
checkpoint, action digest and outcome is unchanged. These additional differences
remain in the receipts; the comparator does not suppress them.

### Activated-ability fixture

Protocol v3 adds an explicit `Activate` action with source copy, six-coordinate
mana payment and announced targets. Ability stack entries carry `ability: true`;
the source stays in its current zone when the ability resolves. Versions 1 and 2
retain their prior action and deck boundaries. Unsupported costs remain rejected.

The 40-card `activated_internal` seed-42 mirror uses all six real definitions:
Llanowar Elves and Elvish Mystic produce mana immediately; Prodigal Sorcerer and
Prodigal Pyromancer tap for damage; Archivist taps to draw; Azure Mage pays mana
to draw. The `activation-probes` policy also submits rejected sickness, tapped
source and missing-payment choices, checking that the Rust state is unchanged.
The native adapters submit the same choices to Forge/XMage and check rejection
atomicity against their own snapshots.

The first live run completed 964 actions and matched both pinned engines,
including source-independent resolution, responses and paid costs before effects.
Its receipt is appended without changing earlier discrepancy receipts. Final
candidate verification must reproduce the complete campaign twice and rerun the
mutation check; this single scenario is not full-suite verification or a formal
refinement claim.

## Trigger, token, counter and prevention audit (protocol 4)

Protocol 4 adds explicit captured-trigger choices, pending-trigger snapshots,
typed token identities and persistent +1/+1 counters. The normalizer compares
all pending triggers as a multiset and compares the chosen placement order on
the actual stack. Pending placement is a choice before priority, not an extra
priority window. Tokens receive distinct trace IDs when the native engine
creates them; physical card identities remain a separate forty-card inventory.
Native token definitions come from pinned XMage classes and Forge text scripts.
Neither adapter creates tokens or applies counter/damage effects itself.

The scripted controllers call native trigger placement and resolution APIs,
including targets on placement and sources that have left the battlefield.
Forge's mandatory counter-type callback accepts only the single +1/+1 choice;
its prevention callback accepts only prevent-all-damage-to-self effects. Multiple
copies protect disjoint recipients and commute. Other replacement compositions
fail explicitly. No arbitrary replacement ordering is claimed.

The first three complete-game receipts execute both real engines: the
triggered/effects pairing (seed 1, 447 actions), and the effects mirror (seeds 1
and 2, 629 and 571 actions). They exercise enter/death triggers, source
disappearance, APNAP pending placement, all three token types, persistent
counters and Dawn Elemental prevention. All sampled preterminal states and
winner/reason agree; the retained terminal combat/death discrepancies remain
visible and the comparison command returns nonzero. These receipts are reference
evidence, not a claim that the expanded formal composition gate has passed.

Two further receipts use the same actual constructors: triggered/effects seed 1
with `shared-effects` (545 actions, 483 checkpoints) deliberately puts counters
on native tokens; triggered/activated seed 1 with `activated-effects` (410
actions, 364 checkpoints) combines trigger placement and counters with creature
mana activation. Their preterminal states and outcomes agree in both engines,
with the same explicitly retained terminal boundary differences. The schedule
selects only the Rust observation's legal actions and supplies those choices to
native controllers; it does not supply expected states to either engine.

Triggered/effects seed 121 with `shared-effects` executes 520 actions and 444
sampled checkpoints per native engine. At action 407, two Doomed Traveler death
triggers belong to the same controller, who places the second captured trigger
first. Both native engines execute that ordering and resolution. All preterminal
checkpoints and outcomes agree; only the final combat list and phase differ.
The suite requires this same-controller choice separately from APNAP placement.
