import generated.MtgEngine
import StateSpec
import Refinement

open Aeneas Aeneas.Std
open mtg_engine

namespace Foundation

def other : Player → Player
  | .One => .Two
  | .Two => .One

theorem player_other_refines (p : Player) : Player.other p = .ok (other p) := by
  cases p <;> simp [Player.other, Player.Insts.CoreCmpPartialEqPlayer.eq, Player.read_discriminant, other]

theorem player_other_involution (p : Player) :
    (do let q ← Player.other p; Player.other q) = .ok p := by
  cases p <;> simp [Player.other, Player.Insts.CoreCmpPartialEqPlayer.eq, Player.read_discriminant]

def deckList (d : cards.Deck) : List cards.Card :=
  match d with
  | .Green => List.replicate 16 0#usize ++
      ([1#usize,2#usize,3#usize,4#usize,5#usize,6#usize].flatMap (List.replicate 4))
  | .White => List.replicate 16 7#usize ++
      ([8#usize,9#usize,10#usize,11#usize,12#usize,13#usize].flatMap (List.replicate 4))

  | .RegistryFixture => List.replicate 16 0#usize ++
      ([1#usize,14#usize,3#usize,4#usize,5#usize,6#usize].flatMap (List.replicate 4))

  | .ReachFixture => List.replicate 16 0#usize ++
      ([1#usize,17#usize,18#usize,4#usize,5#usize,6#usize].flatMap (List.replicate 4))
  | .FlyingFixture => List.replicate 16 7#usize ++
      ([8#usize,9#usize,10#usize,11#usize,15#usize,16#usize].flatMap (List.replicate 4))
  | .HasteFixture => List.replicate 16 19#usize ++ List.replicate 12 20#usize ++ List.replicate 12 21#usize

  | .StrikeFixture => List.replicate 16 7#usize ++
      ([22#usize,23#usize,24#usize,30#usize,31#usize,15#usize].flatMap (List.replicate 4))
  | .VenomFixture => List.replicate 16 0#usize ++
      ([28#usize,29#usize,26#usize,32#usize,33#usize,18#usize].flatMap (List.replicate 4))
  | .RaptorFixture => List.replicate 16 19#usize ++ List.replicate 12 25#usize ++ List.replicate 12 27#usize

  | .StackFixture => List.replicate 16 19#usize ++
      ([20#usize,21#usize,25#usize,34#usize,35#usize,36#usize].flatMap (List.replicate 4))

  | .SpellFixture => [0#usize,0#usize,0#usize,0#usize,0#usize,0#usize,7#usize,7#usize,7#usize,7#usize,7#usize,7#usize,37#usize,37#usize,37#usize,37#usize,37#usize,37#usize,19#usize,19#usize,19#usize,19#usize,19#usize,19#usize,1#usize,1#usize,8#usize,8#usize,34#usize,34#usize,35#usize,35#usize,38#usize,39#usize,40#usize,41#usize,42#usize,43#usize,44#usize,45#usize]
  | .ActivatedFixture => ([0#usize,37#usize,19#usize].flatMap (List.replicate 8)) ++ ([46#usize,47#usize].flatMap (List.replicate 4)) ++ ([48#usize,49#usize,50#usize,51#usize].flatMap (List.replicate 2))
  | .TriggeredFixture => List.replicate 20 0#usize ++ [1#usize,52#usize,53#usize,54#usize,55#usize].flatMap (List.replicate 4)

  | .EffectsFixture => List.replicate 12 7#usize ++ List.replicate 12 19#usize ++ [56#usize,57#usize,58#usize,59#usize].flatMap (List.replicate 4)

/-- Finite closed catalog, independently specified as natural-number facts. -/
def numericFacts : List (Nat × Nat × Nat × Nat) :=
  [(0,0,0,0), (1,1,2,2), (1,1,2,2), (2,1,3,3), (2,1,3,3), (2,2,4,4), (5,1,5,6),
   (0,0,0,0), (0,1,2,1), (0,1,2,1), (1,1,2,2), (1,1,2,2), (3,1,2,4), (4,1,3,5), (1,1,2,2), (3,2,4,4), (3,1,2,2), (1,1,1,3), (3,1,2,4), (0,0,0,0), (0,1,1,1), (2,1,2,2), (1,1,2,1), (0,1,1,1), (1,1,1,1), (3,1,2,1), (4,1,4,4), (4,1,5,5), (0,1,1,1), (0,1,1,1), (1,1,1,3), (0,1,1,1), (3,1,3,3), (3,2,3,5), (0,1,0,0), (1,1,0,0), (1,1,0,0)]

theorem catalog_all_refines (id : Fin 37) :
    ∃ f, cards.Card.facts (Usize.ofNat id.val (by scalar_tac)) = .ok f ∧
      (f.generic.val, f.colored.val, f.power.val, f.toughness.val) = numericFacts[id.val]! := by
  fin_cases id <;> simp [cards.Card.facts, cards.CATALOG, Array.index_usize, numericFacts]

def cardNames : List String :=
  ["Forest", "Grizzly Bears", "Runeclaw Bear", "Centaur Courser", "Nessian Courser",
   "Rumbling Baloth", "Vastwood Gorger", "Plains", "Savannah Lions", "Elite Vanguard",
   "Silvercoat Lion", "Traveling Philosopher", "Pillarfield Ox", "Siege Mastodon", "Bear Cub", "Serra Angel", "Abbey Griffin", "Canopy Spider", "Giant Spider", "Mountain", "Raging Goblin", "Goblin Chariot", "Youthful Knight", "Tundra Wolves", "Fencing Ace", "Ridgetop Raptor", "Stampeding Rhino", "Charging Monstrosaur", "Sedge Scorpion", "Moss Viper", "Daybreak Chaplain", "Trained Caracal", "Brawn", "Greater Basilisk", "Shock", "Lightning Strike", "Arc Trail"]

theorem catalog_identity_all_refines (id : Fin 37) :
    ∃ f, cards.Card.facts (Usize.ofNat id.val (by scalar_tac)) = .ok f ∧
      f.name = toStr cardNames[id.val]! (by fin_cases id <;> rw [U32.max_eq] <;> decide +kernel) ∧
      f.color = (if (id.val = 19 || id.val = 20 || id.val = 21 || id.val = 25 || id.val = 27 || id.val = 34 || id.val = 35 || id.val = 36) then .Red else if (id.val < 7 || id.val = 14 || id.val = 17 || id.val = 18 || id.val = 26 || id.val = 28 || id.val = 29 || id.val = 32 || id.val = 33) then .Green else .White) := by
  fin_cases id <;> simp [cards.Card.facts, cards.CATALOG, Array.index_usize, cardNames]

theorem catalog_refines (id : Fin 34) :
    ∃ f, cards.Card.facts (Usize.ofNat id.val (by scalar_tac)) = .ok f ∧
      (f.generic.val, f.colored.val, f.power.val, f.toughness.val) = numericFacts[id.val]! :=
  catalog_all_refines ⟨id.val, by omega⟩

theorem catalog_identity_refines (id : Fin 34) :
    ∃ f, cards.Card.facts (Usize.ofNat id.val (by scalar_tac)) = .ok f ∧
      f.name = toStr cardNames[id.val]! (by fin_cases id <;> rw [U32.max_eq] <;> decide +kernel) ∧
      f.color = (if (id.val = 19 || id.val = 20 || id.val = 21 || id.val = 25 || id.val = 27 || id.val = 34 || id.val = 35 || id.val = 36) then .Red else if (id.val < 7 || id.val = 14 || id.val = 17 || id.val = 18 || id.val = 26 || id.val = 28 || id.val = 29 || id.val = 32 || id.val = 33) then .Green else .White) := by
  fin_cases id <;> simp [cards.Card.facts, cards.CATALOG, Array.index_usize, cardNames]

/-- Exact numeric parameters for the newly selected land and spell definitions. -/
def spellNumericFacts : List (Nat × Nat × Nat × Nat) :=
  [(0,0,0,0), (2,1,0,0), (2,2,0,0), (1,1,0,0), (3,1,0,0),
   (0,1,0,0), (1,1,0,0), (0,1,0,0), (1,1,0,0)]

theorem spell_catalog_refines (id : Fin 9) :
    ∃ f, cards.Card.facts (Usize.ofNat (37 + id.val) (by scalar_tac)) = .ok f ∧
      (f.generic.val, f.colored.val, f.power.val, f.toughness.val) =
        spellNumericFacts[id.val]! := by
  fin_cases id <;> simp [cards.Card.facts, cards.CATALOG, Array.index_usize, spellNumericFacts]

/-- The primitives reached through the actual engine extraction retain the
    existing standalone-kernel correspondence, without external kernel stubs. -/
theorem engine_lethal_refines (toughness marked : U16) :
    mtg_engine.mtg_kernel.lethal toughness marked =
      .ok (MtgSpec.lethal toughness.val marked.val) := by
  exact lethal_refines toughness marked

theorem engine_life_refines (life damage : U16) :
    ∃ result, mtg_engine.mtg_kernel.lose_life life damage = .ok result ∧
      result.val = MtgSpec.loseLife life.val damage.val := by
  exact lose_life_refines life damage

private theorem add_eval (x y : Usize) :
    (x + y : Result Usize) = UScalar.tryMk .Usize (x.val + y.val) := rfl

set_option maxRecDepth 4096 in
theorem deck_refines (d : cards.Deck) :
    ∃ v, cards.Deck.cards d = .ok v ∧ v.val = deckList d := by
  cases d <;> rcases System.Platform.numBits_eq with hbits | hbits <;>
    simp [cards.Deck.cards, cards.GREEN_DECK, cards.WHITE_DECK, cards.REGISTRY_FIXTURE_DECK, cards.REACH_FIXTURE_DECK, cards.FLYING_FIXTURE_DECK, cards.HASTE_FIXTURE_DECK, cards.STRIKE_FIXTURE_DECK, cards.VENOM_FIXTURE_DECK, cards.RAPTOR_FIXTURE_DECK, cards.STACK_FIXTURE_DECK, cards.SPELL_FIXTURE_DECK, cards.ACTIVATED_FIXTURE_DECK, cards.TRIGGERED_FIXTURE_DECK, cards.EFFECTS_FIXTURE_DECK, cards.Deck.Insts.CoreCmpPartialEqDeck.eq,
      cards.Deck.read_discriminant, alloc.vec.FromVecArray.from, deckList,
      add_eval, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
      Result.ofOption, hbits]

theorem player_index_refines (p : Player) :
    Player.index p = .ok (match p with | .One => 0#usize | .Two => 1#usize) := by
  cases p <;> simp [Player.index, Player.Insts.CoreCmpPartialEqPlayer.eq, Player.read_discriminant]

theorem land_all_refines (id : Fin 37) :
    cards.Card.is_land (Usize.ofNat id.val (by scalar_tac)) =
      .ok (id.val = 0 || id.val = 7 || id.val = 19) := by
  fin_cases id <;> simp [cards.Card.is_land, cards.Card.facts, cards.CATALOG, Array.index_usize]

theorem land_refines (id : Fin 34) :
    cards.Card.is_land (Usize.ofNat id.val (by scalar_tac)) =
      .ok (id.val = 0 || id.val = 7 || id.val = 19) :=
  land_all_refines ⟨id.val, by omega⟩

theorem deck_size_and_lands (d : cards.Deck) :
    ∃ v, cards.Deck.cards d = .ok v ∧ v.val.length = 40 ∧
      (v.val.filter (fun c => c.val = 0 || c.val = 7 || c.val = 19 || c.val = 37)).length =
        (if d = .SpellFixture ∨ d = .ActivatedFixture ∨ d = .EffectsFixture then 24 else if d = .TriggeredFixture then 20 else 16) ∧
      (v.val.filter (fun c => !(c.val = 0 || c.val = 7 || c.val = 19 || c.val = 37))).length =
        (if d = .SpellFixture ∨ d = .ActivatedFixture ∨ d = .EffectsFixture then 16 else if d = .TriggeredFixture then 20 else 24) := by
  obtain ⟨v, hv, hl⟩ := deck_refines d
  refine ⟨v, hv, ?_⟩
  rw [hl]
  cases d <;> decide +kernel

theorem deck_composition (d : cards.Deck) :
    ∃ v, cards.Deck.cards d = .ok v ∧
      v.val.map (·.val) = TwoDeck.deck d := by
  obtain ⟨v, hv, hl⟩ := deck_refines d
  refine ⟨v, hv, ?_⟩
  rw [hl]
  cases d <;> simp [deckList, TwoDeck.deck, List.range_succ]

#print axioms spell_catalog_refines
#print axioms catalog_identity_refines
#print axioms engine_lethal_refines
#print axioms engine_life_refines
#print axioms player_index_refines
#print axioms land_refines
#print axioms deck_size_and_lands
#print axioms deck_composition

#print axioms deck_refines
#print axioms catalog_refines
#print axioms player_other_refines
#print axioms player_other_involution
end Foundation
