# The tiny table's rules contract

This is a closed two-player teaching game, not a general Magic engine or a
Constructed format. Player One starts by agreement (CR 103.1). Each chosen deck
has 40 cards: 16 of its basic land and 24 creatures. Exact recipes are listed
in the [shared registry guide](shared-registry.md). Mirror matches work.
Flying, reach, vigilance, haste, first strike, double strike, trample, deathtouch
and lifelink are supported, together with the Forest-conditioned graveyard trample
grant. There are no sideboards, tokens, other keywords, instants,
non-mana activated abilities, triggers, planeswalkers, or multiplayer.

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
  with no effects, and one draw (504). Empty-library draw loses (704.5b).
- Main phases (505): one land per turn (305.2), colored and generic costs
  (107.4, 601.2f–h), creature spells resolve (608). Unsupported card names are
  explicitly rejected; there is no public constructor for arbitrary cards.
- Summoning sickness (302.6) prevents attacking unless the creature has haste.
  Haste changes this eligibility, not stored control history or other timing
  restrictions. Attacking taps (508.1f) unless the creature has vigilance; every
  creature may be declared only once per combat even if it stays untapped.
  Untapped creatures may block regardless of sickness (509.1a). Flying attackers
  require flying or reach blockers; reach itself does not restrict blockers.
  Attack and block declarations are optional. Multiple blockers are allowed.
  A creature blocks only one attacker. Except for the typed Brawn graveyard trample
  program, keyword grants/removal and control-changing effects are unsupported. Shared tap-symbol eligibility is tested, but no creature
  activated action is exposed in this stage.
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

## Collapsed choices and representation

Only lands produce mana, each deck is monocolored, and no card reacts to mana
abilities, tapping lands, casting, entering, or passing priority. Casting pays
with matching-color lands first, then any available basic lands for generic
cost. It taps exactly the cost, never an unusable color for colored mana.
Choosing between identical untapped basic lands has no rules consequence here.
Explicit floating mana is omitted: spending it can always be represented by
activating those same lands during payment; unused mana disappears at the
step/phase boundary (106.4). Tapping lands purely to waste mana is omitted.

All priority passes with no legal non-mana spell or ability are collapsed
(117.3–117.4); creature spells resolve without responses. There is no opportunity
for either player to alter the board between attack/block/damage choices in this
pool. The incremental declaration and allocation actions are UI/API substeps of
one rules decision, not additional priority windows. Every complete legal
attack set, block assignment, and damage allocation is expressible. Intermediate
choices are visible but the other player cannot act on them. Empty combat
skips blocking and damage. Forced single-blocker allocation is currently still
shown one point at a time for a consistent interface.

The formal mana projection compares successful gameplay-action languages and
non-mana state/outcomes. Equal-cost land choices retain exact budgets and menus;
voluntary waste can reduce availability, so neither raw tap flags nor rejected
cast responses are equated after waste. The full typed-API refinement separately
covers all rejected calls. The substep comparison observes complete decision
boundaries while retaining visible intermediate choices and exclusive ownership.
See [the composed proof boundary](proof-composition.md) for the exact statements.

Life uses nonnegative `u16` remaining life: each simultaneous step computes
`max(0, life + lifelink gain - damage)` before checking lethal life. This preserves the outcome but does not preserve the
negative life total after lethal damage. No supported card observes negative
life. The kernel's executable Lean model uses natural truncated subtraction.

## Capacities and determinism

There are exactly 80 card objects and no ways to create, return, steal, or
reanimate cards. A card enters the battlefield at most once: IDs 0–79 fit in
`u8`; the next ID may be 80 after the final entry. Combat uses an 80-entry damage
array; a player can have at most 24 creatures and 16 lands. Damage assigned by either player is at most 120 (at most 240 combined), so
`u16` safely represents all damage and life calculations.
Vectors grow only to deck-derived bounds (hand/library/graveyard ≤40 per player,
board ≤40 per player, attackers/blockers ≤24 per player). Legal menus are at
most 24×24 block pairs plus Finish and Concede, not exponential full assignments.
A game must end by a failed draw within 83 turns; there is no library replenishing
after mulligans. The engine retains no action log; caller-owned replay storage
is separate. These bounds apply to reachable states, not fabricated unit fixtures.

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
