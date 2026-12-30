import RegistryData

open Aeneas Aeneas.Std

deriving instance DecidableEq for mtg_engine.cards.Deck

/- Independent mathematical state vocabulary for the two-deck model. Naturals
    describe counters without importing Rust overflow or memory behavior. -/
namespace TwoDeck
inductive Player where | one | two deriving DecidableEq
inductive Phase where
  | mulligan | bottom | main1 | attack | block | damage | main2 | cleanup
  deriving DecidableEq
inductive Loss where | life | emptyLibrary | concession deriving DecidableEq
structure Permanent where
  id : Nat
  card : Nat
  tapped : Bool
  sick : Bool
  damage : Nat
  temporaryPower : Int := 0
  temporaryToughness : Int := 0
  temporaryGrants : mtg_engine.keywords.Keywords := ⟨false, false, false, false, false, false, false, false, false⟩
  plusOneCounters : Nat := 0
  token : Option mtg_engine.tokens.Definition := none
structure Seat where
  life : Nat
  hand : List Nat
  library : List Nat
  graveyard : List Nat
  board : List Permanent
structure Combat where
  attacker : Nat
  blockers : List Nat
  blocked : Bool
  assigned : List Nat
  assignedPlayer : Nat
inductive PriorityPoint where
  | upkeep | draw | beginningCombat | afterAttackers | afterBlockers
  | afterFirstDamage | afterDamage | endCombat | endStep
  deriving DecidableEq, Repr

inductive Target where
  | player (p : Player)
  | creature (id : Nat)
  deriving DecidableEq

structure State where
  seats : Player → Seat
  active : Player
  actor : Player
  turn : Nat
  phase : Phase
  rng : Nat
  nextId : Nat
  landPlayed : Bool
  mana : Player → List Nat
  stack : List (Nat × Player)
  stackTargets : List (List Target)
  stackAbilities : List (Option (Nat × mtg_engine.spells.Program))
  priorityPoint : Option PriorityPoint
  priorityActive : Player
  priorityHolder : Player
  priorityPassed : Bool
  combat : List Combat
  firstDamageStep : Bool
  earlyParticipants : List Nat
  kept : Player → Bool
  declarations : Player → Option Bool -- true means mulligan
  mulligans : Player → Nat
  bottom : Player → Nat
  outcome : Option (Option Player × Loss)

/-- A controller can gain at most 200 life in either combat damage step.
    Completed turns and the current combat boundary supply separate allowances. -/
def combatAllowance (s : State) : Nat :=
  match s.priorityPoint with
  | some .afterDamage | some .endCombat => 400
  | _ => match s.phase with
    | .main2 | .cleanup => 400
    | .damage => if !s.firstDamageStep && !s.earlyParticipants.isEmpty then 200 else 0
    | _ => 0

def lifeCeiling (s : State) : Nat := 20 + 400*(s.turn-1) + combatAllowance s

def LifeClock (s : State) : Prop :=
  (∀ p, (s.seats p).life ≤ lifeCeiling s) ∧
  (s.firstDamageStep = true → s.earlyParticipants ≠ [])

def other : Player → Player | .one => .two | .two => .one
def deck (white : mtg_engine.cards.Deck) : List Nat :=
  match white with
  | .Green => List.replicate 16 0 ++ [1,2,3,4,5,6].flatMap (List.replicate 4)
  | .White => List.replicate 16 7 ++ [8,9,10,11,12,13].flatMap (List.replicate 4)
  | .RegistryFixture => List.replicate 16 0 ++ [1,14,3,4,5,6].flatMap (List.replicate 4)
  | .ReachFixture => List.replicate 16 0 ++ [1,17,18,4,5,6].flatMap (List.replicate 4)
  | .FlyingFixture => List.replicate 16 7 ++ [8,9,10,11,15,16].flatMap (List.replicate 4)
  | .HasteFixture => List.replicate 16 19 ++ List.replicate 12 20 ++ List.replicate 12 21

  | .StrikeFixture => List.replicate 16 7 ++ [22,23,24,30,31,15].flatMap (List.replicate 4)
  | .VenomFixture => List.replicate 16 0 ++ [28,29,26,32,33,18].flatMap (List.replicate 4)
  | .RaptorFixture => List.replicate 16 19 ++ List.replicate 12 25 ++ List.replicate 12 27

  | .StackFixture => List.replicate 16 19 ++ [20,21,25,34,35,36].flatMap (List.replicate 4)
  | .SpellFixture => [0,0,0,0,0,0,7,7,7,7,7,7,37,37,37,37,37,37,19,19,19,19,19,19,1,1,8,8,34,34,35,35,38,39,40,41,42,43,44,45]
  | .ActivatedFixture => ([0,37,19].flatMap (List.replicate 8)) ++ ([46,47].flatMap (List.replicate 4)) ++ ([48,49,50,51].flatMap (List.replicate 2))
  | .TriggeredFixture => List.replicate 20 0 ++ [1,52,53,54,55].flatMap (List.replicate 4)

  | .EffectsFixture => List.replicate 12 7 ++ List.replicate 12 19 ++ [56,57,58,59].flatMap (List.replicate 4)

def deckColor : mtg_engine.cards.Deck → mtg_engine.cards.Color
  | .White | .FlyingFixture | .StrikeFixture => .White
  | .HasteFixture | .RaptorFixture | .StackFixture => .Red
  | _ => .Green

def allCards (s : Seat) := s.hand ++ s.library ++ s.graveyard ++ s.board.map (·.card)
def land (c : Nat) : Prop := c = 0 ∨ c = 7 ∨ c = 19 ∨ c = 37
def power (c : Nat) : Nat := ([0,2,2,3,3,4,5,0,2,2,2,2,2,3,2,4,2,1,2,0,1,2,2,1,1,2,4,5,1,1,1,1,3,3,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,1,1,1,0,3,1,0,0] : List Nat)[c]!
def toughness (c : Nat) : Nat := ([0,2,2,3,3,4,6,0,1,1,2,2,4,5,2,4,2,3,4,0,1,2,1,1,1,1,4,5,1,1,3,1,3,5,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,3,1,0,3,1,0,0] : List Nat)[c]!
/-- Runtime characteristic layers: printed values plus selected temporary
    additions, clamped only when converted to combat's unsigned quantity. -/
def combatPower (p : Permanent) : Nat := (((if p.token.isSome then 1 else power p.card) : Int) + p.temporaryPower + p.plusOneCounters).toNat
def effectiveToughness (p : Permanent) : Int := ((if p.token.isSome then 1 else toughness p.card) : Int) + p.temporaryToughness + p.plusOneCounters

def flying (id : Nat) : Bool := id == 15 || id == 16 || id == 56
def reach (id : Nat) : Bool := id == 17 || id == 18
def vigilance (id : Nat) : Bool := id == 15 || id == 16
def haste (id : Nat) : Bool := id == 20 || id == 21 || id == 27
def firstStrike (id : Nat) : Bool := id == 22 || id == 23
def doubleStrike (id : Nat) : Bool := id == 24 || id == 25
def trample (id : Nat) : Bool := id == 26 || id == 27 || id == 32
def deathtouch (id : Nat) : Bool := id == 28 || id == 29 || id == 33
def lifelink (id : Nat) : Bool := id == 30 || id == 31
def dealsDamage (s : State) (p : Permanent) : Bool :=
  if s.firstDamageStep then decide (p.id ∈ s.earlyParticipants)
  else !decide (p.id ∈ s.earlyParticipants) || ((p.token.isNone && doubleStrike p.card) || p.temporaryGrants.double_strike)

def boardIds (s : State) := (s.seats .one).board.map (·.id) ++ (s.seats .two).board.map (·.id)

def seatValid (white : mtg_engine.cards.Deck) (s : Seat) (stacked : List Nat := []) : Prop :=
  (allCards s ++ stacked).Perm (deck white) ∧ s.life ≤ 40000 ∧
  s.hand.length ≤ 40 ∧ s.library.length ≤ 40 ∧ s.graveyard.length ≤ 40 ∧ s.board.length ≤ 40 ∧
  ∀ p ∈ s.board, p.card < 52 ∧ p.damage ≤ 240 ∧ (land p.card ∨ (p.damage : Int) < effectiveToughness p)

/-- Phase constraints describe observable API substeps, not extra priority windows.
    Initialization and preservation of this predicate are obligations for stages 2–7. -/
def Valid (decks : Player → mtg_engine.cards.Deck) (s : State) : Prop :=
  (∀ p, seatValid (decks p) (s.seats p)
    ((s.stack.filter (fun spell => spell.2 == p)).map Prod.fst)) ∧
  (boardIds s).Nodup ∧ (∀ id ∈ boardIds s, id < s.nextId) ∧ s.nextId ≤ 80 ∧
  1 ≤ s.turn ∧ s.turn ≤ 83 ∧ s.rng < 2^64 ∧
  s.active = (if s.turn % 2 = 1 then .one else .two) ∧
  ((s.phase = .mulligan ∨ s.phase = .bottom) →
    s.nextId = 0 ∧ s.landPlayed = false ∧
    ∀ p, (s.seats p).life = 20 ∧ (s.seats p).board = [] ∧
      (s.seats p).graveyard = [] ∧
      (s.seats p).hand.length + s.mulligans p = 7 + s.bottom p) ∧
  (∀ p, s.bottom p ≤ s.mulligans p ∧ s.mulligans p ≤ 7) ∧
  (∀ p, s.kept p = true → s.bottom p = 0 ∧ s.declarations p = none) ∧
  (s.phase = .mulligan → s.kept s.actor = false ∧ s.declarations s.actor = none ∧
    (∀ p, s.bottom p = 0) ∧ s.turn = 1 ∧ s.combat = []) ∧
  (s.phase = .bottom → 0 < s.bottom s.actor ∧ (∀ p, s.declarations p = none) ∧
    s.turn = 1 ∧ s.combat = []) ∧
  (s.phase ≠ .mulligan → s.phase ≠ .bottom →
    (∀ p, s.kept p = true ∧ s.bottom p = 0 ∧ s.declarations p = none) ∧
    s.actor = (if s.priorityPoint.isSome ∨ s.phase = .main1 ∨ s.phase = .main2 then s.priorityHolder
      else if s.phase = .block then other s.active else s.active)) ∧
  s.priorityActive = s.active ∧
  ((s.phase ≠ .main1 ∧ s.phase ≠ .main2 ∧ s.priorityPoint = none) → s.stack = []) ∧
  (∀ spell ∈ s.stack, spell.1 < 52 ∧ ¬land spell.1) ∧
  (s.phase = .cleanup → 7 < (s.seats s.active).hand.length) ∧
  ((s.phase = .main1 ∨ s.phase = .main2 ∨ s.phase = .cleanup) → s.combat = []) ∧
  (s.combat.map (·.attacker)).Nodup ∧ (s.combat.flatMap (·.blockers)).Nodup ∧
  (∀ c ∈ s.combat,
    (∃ a ∈ (s.seats s.active).board, a.id = c.attacker ∧ ¬land a.card ∧
      a.tapped = !(vigilance a.card || a.temporaryGrants.vigilance) ∧ (a.sick = false ∨ (haste a.card || a.temporaryGrants.haste) = true) ∧ c.assignedPlayer + c.assigned.sum ≤ combatPower a) ∧
    c.assigned.length = c.blockers.length ∧
    (c.blockers ≠ [] → c.blocked = true) ∧
    (∀ id ∈ c.blockers, ∃ b ∈ (s.seats (other s.active)).board,
      b.id = id ∧ ¬land b.card ∧ b.tapped = false) ∧
    (s.phase = .attack → c.blockers = [] ∧ c.blocked = false ∧ c.assignedPlayer = 0) ∧
    (s.phase = .block → c.assignedPlayer + c.assigned.sum = 0)) ∧
  (s.phase = .damage → s.priorityPoint = none → ∃ c ∈ s.combat, c.blockers ≠ [] ∧
    ∃ a ∈ (s.seats s.active).board, a.id = c.attacker ∧ dealsDamage s a = true ∧ c.assignedPlayer + c.assigned.sum < combatPower a) ∧
  (match s.outcome with
    | none => ∀ p, 0 < (s.seats p).life
    | some (some winner, .life) =>
        (s.seats (other winner)).life = 0 ∧ 0 < (s.seats winner).life
    | some (none, .life) => ∀ p, (s.seats p).life = 0
    | some (some winner, .emptyLibrary) =>
        (s.seats (other winner)).library = [] ∧ ∀ p, 0 < (s.seats p).life
    | some (some winner, .concession) => winner = other s.actor ∧ ∀ p, 0 < (s.seats p).life
    | some (none, _) => False)

def player : mtg_engine.Player → Player | .One => .one | .Two => .two
def rustPlayer : Player → mtg_engine.Player | .one => .One | .two => .Two
def phase : mtg_engine.Phase → Phase
  | .Mulligan => .mulligan | .Bottom => .bottom | .Main1 => .main1 | .Attack => .attack
  | .Block => .block | .Damage => .damage | .Main2 => .main2 | .Cleanup => .cleanup
def loss : mtg_engine.Loss → Loss
  | .Life => .life | .EmptyLibrary => .emptyLibrary | .Concession => .concession
def permanent (p : mtg_engine.Permanent) : Permanent :=
  ⟨p.id.val, p.card.val, p.tapped, p.sick, p.damage.val,
    p.temporary.power.val, p.temporary.toughness.val, p.temporary.grants, p.plus_one_counters.val, p.token⟩
def seat (s : mtg_engine.Seat) : Seat :=
  ⟨s.life.val, s.hand.val.map (·.val), s.library.val.map (·.val),
    s.graveyard.val.map (·.val), s.board.val.map permanent⟩
def combat (c : mtg_engine.Combat) : Combat :=
  ⟨c.attacker.val, c.blockers.val.map (·.val), c.blocked, c.assigned.val.map (·.val), c.assigned_player.val⟩
def atPlayer {α} (a : Array α 2#usize) (p : Player) : α :=
  match p with | .one => a[0] | .two => a[1]
def priorityPoint : mtg_engine.PriorityPoint → PriorityPoint
  | .Upkeep => .upkeep | .Draw => .draw
  | .BeginningCombat => .beginningCombat | .AfterAttackers => .afterAttackers
  | .AfterBlockers => .afterBlockers | .AfterFirstDamage => .afterFirstDamage
  | .AfterDamage => .afterDamage | .EndCombat => .endCombat | .EndStep => .endStep
def target : mtg_engine.Target → Target
  | .Player p => .player (player p)
  | .Creature id => .creature id.val
def targets : mtg_engine.Targets → List Target
  | .None => []
  | .One a => [target a]
  | .Two a b => [target a, target b]
def abstract (g : mtg_engine.Game) : State := {
  seats := fun p => seat (atPlayer g.seats p)
  active := player g.active, actor := player g.actor, turn := g.turn.val
  phase := phase g.phase, rng := g.rng.val, nextId := g.next_id.val
  landPlayed := g.land_played, combat := g.combat.val.map combat
  mana := fun p => (atPlayer g.mana p).amounts.val.map UScalar.val
  stack := g.stack.val.map (fun spell => (spell.card.val, player spell.controller))
  stackTargets := g.stack.val.map (fun spell => targets spell.targets)
  stackAbilities := g.stack.val.map (fun spell => spell.ability.map (fun (source, program) => (source.val, program)))
  priorityPoint := g.priority_point.map priorityPoint
  priorityActive := player g.priority.active
  priorityHolder := player g.priority.holder
  priorityPassed := g.priority.passed
  firstDamageStep := g.first_damage_step
  earlyParticipants := g.early_participants.val.map (·.val)
  kept := atPlayer g.kept
  declarations := fun p => (atPlayer g.declarations p).map (fun d =>
    match d with | .Keep => false | .Mulligan => true)
  mulligans := fun p => (atPlayer g.mulligans p).val
  bottom := fun p => (atPlayer g.bottom p).val
  outcome := g.outcome.map (fun o => (o.winner.map player, loss o.reason)) }

/-- All runtime fields are related; seed/RNG is retained here but must be absent
    from the player observation relation in stage 6. Validity is a separate goal. -/
def Rel (g : mtg_engine.Game) (s : State) : Prop := abstract g = s
end TwoDeck
