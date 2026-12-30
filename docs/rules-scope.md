# The tiny table's rules contract

This is a closed two-player teaching game, not a general Magic engine or a
Constructed format. Player One starts by agreement (CR 103.1). Each chosen deck
has 40 cards. Public teaching decks contain 16 basic lands and 24 creatures;
the internal stack scenario replaces twelve creatures with reviewed damage spells. Exact recipes are listed
in the [shared registry guide](shared-registry.md). Mirror matches work.
Flying, reach, vigilance, haste, first strike, double strike, trample, deathtouch
and lifelink are supported, together with the Forest-conditioned graveyard trample
grant. Internal stack scenarios also support Shock, Lightning Strike and Arc Trail.
Internal fixtures also exercise the bounded triggered, token, counter and
prevention semantics described in [the shared-effect contract](triggered-effects.md).
There are no sideboards, arbitrary token templates, other keywords, sacrifice
costs, planeswalkers or multiplayer.

## Sources

Rules pinned to **November 6, 2026**, retrieved December 12, 2026:
[Wizards Comprehensive Rules](https://media.wizards.com/2026/downloads/MagicCompRules%2020261106.txt),
linked from [the official rules page](https://magic.wizards.com/en/rules).
Original card facts were queried from Scryfall's exact-name API on December 12, 2026.
Added definitions retain per-record source identities, retrieval timestamps and
Oracle-content hashes in `data/registry-source.json`. The small factual
[catalog](../data/cards.json) includes a source URL for every card, without art.
The Rust catalog has the same facts; `scripts/check-catalog` checks their parity.

## Implemented transitions

- 20 life and seven-card hands: CR 103.4–103.5. London mulligan declarations
  happen starting-player first and are public in observations and the CLI,
  together with prior kept-hand status. Only after both declarations do redraws occur.
  Each redraw is seven cards followed by player-chosen bottom cards, in any
  order, equal to that player's mulligan count. A subsequent mulligan shuffles
  those bottom cards along with the rest of the library and remaining hand.
  At seven mulligans only keeping is legal. The first chosen bottom card is
  deepest; every permutation is expressible. Players who keep leave the rounds.
- First player skips their first draw (103.8a); thereafter untap (502), upkeep
  with shared priority, and one draw followed by priority (504). Empty-library draw loses (704.5b).
- Main phases (505): one land per turn (305.2), colored and generic costs
  (107.4, 601.2f–h), creature spells enter the stack and resolve after both players pass (608). Unsupported card names are
  explicitly rejected; there is no public constructor for arbitrary cards.
- Summoning sickness (302.6) prevents attacking unless the creature has haste.
  Haste changes this eligibility, not stored control history or other timing
  restrictions. Attacking taps (508.1f) unless the creature has vigilance; every
  creature may be declared only once per combat even if it stays untapped.
  Untapped creatures may block regardless of sickness (509.1a). Flying attackers
  require flying or reach blockers; reach itself does not restrict blockers.
  Attack and block declarations are optional. Multiple blockers are allowed.
  A creature blocks only one attacker. Except for the typed Brawn graveyard trample
  program and the selected temporary flying grants, other keyword grants/removal
  and control-changing effects are unsupported. Creature tap-symbol costs use
  the same sickness/haste eligibility rules.
- Combat damage (510.1–510.4): first strike or double strike requires an early
  step. The early eligibility snapshot, surviving participants and double strike
  determine normal-step participation. Each step applies simultaneous damage,
  lifelink gains and state-based actions before the next step begins.
  Attackers allocate all power one point at a time among blockers in any order;
  overassignment is legal. Trample permits player damage after every surviving
  blocker has lethal damage assigned, including marked damage or positive
  deathtouch damage. Blockers assign full power to their sole attacker.
  Historical blocked status remains after blocker removal: only trample permits
  that blocked attacker to hit the player. Deathtouch requires positive damage.
  Lifelink credits actual damage, including overkill, before lethal life is checked;
  loss of life alone does not grant life. Creature damage and deaths are simultaneous.
- Brawn's typed program is active only in its controller's graveyard while that
  player controls a Forest. It is re-evaluated in each damage step, including when
  Brawn dies during the early step. No priority action is added by this static ability.
- Second main phase, then discard to seven (514.1), then simultaneous damage
  removal (514.2). Cleanup cannot be skipped while a discard remains.
- Terminal games have no legal actions. Rejected actions change nothing,
  including RNG state. A concession is available to the deciding player;
  out-of-turn concession is outside this turn-based API.

## Priority, payment and decision ownership

Both players receive priority in active-player order at each supported window.
One pass transfers priority; consecutive passes resolve the top stack object or,
if the stack is empty, advance the step or phase. Taking an action resets the
pass count. Resolution gives priority to the active player. Creature spells and
Arc Trail require the active player's main phase and an empty stack; Shock and
Lightning Strike can respond whenever their controller has priority.

Basic-land mana abilities resolve immediately without using the stack. Each
`ActivateMana` names an untapped source and adds one unit of its color. Casting
names six payment amounts and any required targets, consumes floating mana,
removes the card from hand and adds its stack object atomically. Invalid casts
leave the entire state unchanged. Pools empty at step and phase boundaries.
Targets must be legal when chosen and are rechecked at resolution. A spell with
all targets illegal has no effects; a spell with some legal targets applies its
corresponding effects only to those targets. State-based removals happen before
priority returns, including removal of dead combat participants.

The internal activation fixture adds Llanowar Elves and Elvish Mystic (tap for
one green mana), Prodigal Sorcerer and Prodigal Pyromancer (tap to deal one damage
to any target), Archivist (tap to draw one), and Azure Mage (pay three generic
and one blue to draw one). Non-mana activations capture their program, controller,
source identity and chosen targets on the stack. Removing the source does not
remove its ability. Costs are paid at announcement and never refunded because
a target becomes illegal. The selected mana abilities resolve immediately;
no response window occurs between their payment and production. Unsupported
sacrifice, life, discard, variable and composite costs are rejected.

The internal 40-card spell fixture adds Island, Divination, Concentrate, Plummet,
Vengeance, Giant Growth, Titanic Growth, Jump and Mighty Leap. Divination and
Concentrate share the controller-bound draw instruction with quantities two and
three. Plummet and Vengeance share destruction with flying and tapped creature
filters. Giant Growth, Titanic Growth and Mighty Leap share additive temporary
stat changes; Jump and Mighty Leap grant flying. Shock, Lightning Strike and
Arc Trail execute the same typed damage dispatcher with their individual target
slots and quantities. A damage instruction marks a creature; destruction moves
it to its owner's graveyard regardless of damage or toughness.

The selected continuous-effect subset consists of ability grants in layer 6 and
additive power/toughness changes in layer 7c. Grants combine by union and additions
by sum, leaving immutable definitions unchanged. Temporary grants and additions expire during cleanup as marked damage is cleared;
+1/+1 counters persist. Brawn grants trample from the current graveyard/Forest state.
Dawn Elemental prevents each damage event before marking, deathtouch and lifelink.
Setting or switching characteristics, removing abilities, copy effects, competing
replacement choices and arbitrary dependencies are outside this registry boundary.
Drawing attempts each prescribed card in sequence; any failed draw remains a
loss even after other draws succeeded. These runtime cases have focused and live
reference regressions; [the shared-effect contract](triggered-effects.md) records
the initialized composition and exact-candidate verification boundary.

Declaration and damage-allocation actions are incremental API decisions owned
by one player; they do not grant intermediate priority. Actual response windows
separate attackers, blockers, first-strike damage and normal damage. Empty combat
skips blockers and damage. Legal-action masks and private observations are shown
only to the deciding player. Bots and scripted CLI play make explicit legal
choices for mana sources, payments, targets and passes.

The retained legacy-deck source-choice comparison transports actual same-color source IDs between
states with equal per-color ready budgets. The original monochrome guarantee
is retained as an explicit corollary. It compares projected activation labels and full
non-mana choices; it does not assert identical raw source-ID menus. Voluntary
waste reduces future resource availability, so its successful continuations are
compared by inclusion. Every instrumented trace retains all actual actions.
See [the composed proof boundary](proof-composition.md) for proof and delivery status.

Life uses nonnegative `u16` remaining life: each simultaneous step computes
`max(0, life + lifelink gain - damage)` before checking lethal life. This preserves the outcome but does not preserve the
negative life total after lethal damage. No supported card observes negative
life. The kernel's executable Lean model uses natural truncated subtraction.

## Capacities and determinism

There are exactly 80 physical cards across the two recipes. Tokens are separate
objects and do not enter physical-card graveyard inventory. No selected effect
returns, steals or reanimates a card. Initialized lifetime allocation credits
bound all battlefield allocations to 120; fresh byte identities are never reused.
Combat uses 240-entry damage/deathtouch arrays. Separate physical inventory keeps
each player's hand, library and graveyard at most 40, while token-aware object
bounds govern boards, combat references and target menus.

Recipe-specific allocation and printed-power credits, at most 16 persistent
counters and bounded temporary additions imply at most 194 effective power per
seat. Lifelink therefore fits the 388-per-turn proof clock and the runtime
400-per-turn diagnostic allowance. Pending triggers and captured stack programs
carry explicit credits; they are not physical cards. Repeated paid activations
consume priority potential. The admitted trigger programs cannot recursively
create new trigger sources or replenish libraries.

The mandatory-draw bound limits live play to 83 turns. An initialized natural
rank spans opening, trigger placement, priority, combat allocation and cleanup:
accepted live prefixes contain fewer than 105,840,000 calls. Independently,
every reachable live position has an accepted non-concession move and a
non-concession continuation to a rules outcome. Rejected calls may stutter.
These are conservative proof bounds for the fixed recipes, not runtime cutoffs
or performance estimates. The engine retains no action log; caller-owned replay
storage is separate. Bounds apply to reachable states, not fabricated unit fixtures.

SplitMix64 with wrapping `u64` arithmetic and rejection-sampled Fisher–Yates
is specified in the source; library top is the end of the vector. A seed,
ordered deck pair, and ordered typed actions reproduce the state. CLI replay v1
stores legal-menu indices, so its compatibility is tied to this engine version.
Recordings and seeds are omniscient debugging artifacts, not safe information
for adversarial players. `Observation` contains no opponent hand identities,
no library order, and no RNG. Bots receive only their observation. Human play
shows only the human hand; public board and graveyard identities remain visible.
The demo is an omniscient debugging transcript, explicitly separate from play.

Decision budgets and EOF are **truncations**, never game-rule draws. No policy
strength or deck balance is claimed. Future work includes richer cards, external
policy adapters, batch/training interfaces, and broader formal refinement.
