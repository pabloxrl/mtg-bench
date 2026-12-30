# Bounded triggered effects

The internal `TriggeredFixture` and `EffectsFixture` contain forty physical cards
each. They execute in the Rust engine and the privileged native-reference trace
entry point. They remain internal fixtures, absent from normal CLI deck selection.
The initialized shared proofs cover all fourteen constructors; exact-candidate
verification and independent review remain release gates. Neither catalog inclusion
nor passing reference scenarios alone establishes formal support.

| Card | Shared semantics |
| --- | --- |
| Elvish Visionary | Enters-the-battlefield trigger; controller draws one |
| Feral Prowler | Death trigger; captured controller draws one |
| Ironshell Beetle | Enters-the-battlefield trigger; choose a creature at placement and add one +1/+1 counter |
| Battlegrowth | Targeted instant using the same counter instruction |
| Doomed Traveler | Death trigger; captured controller creates a white 1/1 flying Spirit |
| Raise the Alarm | Create two white 1/1 Soldiers |
| Dragon Fodder | Create two red 1/1 Goblins |
| Dawn Elemental | Flying and prevention of all damage to this permanent |

Events capture the source object identity, card definition, controller, event
kind and typed effect program. Death capture occurs before battlefield removal.
Captured entries survive their sources and identical entries remain distinct.
This subset needs no other last-known characteristics: its programs do not read
the departed source's power, toughness, counters or later zone contents.

Pending triggers are placed before priority resumes. The active player chooses
the order of their entries, then the nonactive player chooses theirs. The normal
LIFO stack subsequently resolves that order. Targets belong to placement, not
event capture; an entry with no legal required target is removed without being
placed. Resolution checks current target legality using object identity. No
player receives priority between individual placement choices in the batch.

Tokens have typed definitions distinct from physical card definitions. Each
creation allocates a fresh object identity. The stored source-card handle is
provenance, not inherited power, toughness, keywords, triggers or activated
abilities. A token leaving the battlefield ceases to exist and is not appended
to the physical-card graveyard inventory. These templates have no death
triggers of their own; arbitrary token abilities and nonbattlefield token
interactions are rejected. There are no blink, return, copy or control-changing
effects in this registry. A future return effect must allocate a new object
identity rather than reuse an old target identity.

Counters persist through cleanup and contribute to both effective power and
toughness. Intrinsic characteristics, ability grants, temporary additions and
counters remain distinct fields. The selected continuous effects combine
ability grants by union in layer 6 and additive statistics in layer 7c. The
existing Brawn grant depends on its controller's graveyard and a controlled
Forest, and is recomputed from the current state. No setting, switching,
copying, dependency or arbitrary layer system is claimed.

Dawn Elemental's self-prevention applies to each damage event before marked
damage, deathtouch and lifelink consequences. Combat allocation still uses
lethal-assignment rules before prevention; prevention does not prevent trample
assignment to a player. Multiple copies protect disjoint recipients and commute.
Damage redirection, prevention shields, unpreventable damage and competing
replacement choices are outside the accepted representation.

The selected triggers cannot recur through returning cards, token abilities or
recursive event programs. One-shot program credits transfer between physical
cards, pending captures and stack payloads; allocation and counter growth must
consume those credits. Finite physical-card inventory alone is not a bound on
token objects. The implementation uses fresh byte identities and 240-entry
damage/deathtouch arrays. The shared invariant tracks physical inventory, identities, pending events and
allocation/counter credits through actual extracted instructions and API calls.
Recipe-derived bounds allow at most 120 lifetime objects and 16 counters across
both players. These bounds are initialized and preserved through finite API
histories, including rejection atomicity. A separate terminal-safe invariant
establishes that the actual runtime diagnostic returns `Ok` after those histories.
`SharedEffectReplay.initialized` separately connects every accepted action to its
independent exact effect, precise legal menu and authorized observation. It retains
atomic rejection through arbitrary typed API histories. `SharedGlobalObserve`
also proves observation noninterference for hidden hands, library order and RNG.

The global progress measure combines remaining mandatory draws, turn stages,
opening declarations/bottom selections, combat declarations/assignments and a
weighted priority measure. It accounts for repeated paid activations and newly
created objects. `SharedProgressReplay.initialized` proves that every accepted
non-concession live successor decreases this measure, and accepted live prefixes
contain fewer than 105,840,000 calls. This is a conservative proof bound, not a
runtime cutoff or a performance estimate. Rejected requests may stutter. A
separate initialized theorem, `SharedCompletion.initialized`, establishes an actual
non-concession successor for every live position and a non-concession continuation
to a rules outcome within 105,840,000 calls. This availability result and strict
descent jointly exclude stuck live states and infinite accepted live play.

Focused Rust tests cover source disappearance, placement timing, simultaneous
ownership/order, rejection atomicity, token identities/zones, counters and
cross-family damage interactions. The [native reference suite](../references/README.md)
executes all selected effects, including counters on tokens, APNAP placement and
a live same-controller choice that reverses capture order. It retains the
documented terminal debug-state discrepancies instead of treating them as
matching states.

The `SharedExact*` proof components retain the allocation credit of the actual
two recipes. This preserves the correlation between token production and
printed creature power: each recipe's allocation credit plus its printed
excess power is at most 100. With the opposite recipe's allocation credit at
most 60, persistent counters at most 16 and temporary power at most 18, the
resulting per-seat power bound is 194. The actual damage ledger then bounds
lifelink by 194 per damage step. The corresponding 388-per-turn clock fits the
unchanged runtime diagnostic allowance of 400 per turn. The combined
resource, protocol, combat, type, draw and life-clock conditions now have checked
initialization and preservation through all accepted action families and finite
API histories. Ordinary menus derive hand bounds from physical-card conservation
and battlefield bounds from token allocation separately. Captured-trigger menus
retain APNAP ownership and exact target/placement order. The independent effect,
diagnostic and completion roots are checked against the actual extracted Rust.
Fresh coverage/axiom audits, full verification and independent review must pass
for the exact delivered candidate. These results do not expose arbitrary deck
imports or expand the selected mechanic templates.

Replay v3 retains the GH-35 and GH-36 fingerprints only for the nine existing
public deck names. Those identities cannot authorize the new internal fixtures
or unknown recipes. Complete [teaching](../tests/fixtures/activated-v3-replay.txt)
and [advanced-combat](../tests/fixtures/activated-combat-v3-replay.txt) recordings
were captured from the actual supplied GH-36 base at `5a0433d`; the CLI gate
checks every recorded choice and the terminal outcome. Unknown registry revisions
remain rejected. This compatibility adapter remains tested, outside the rules proof.
