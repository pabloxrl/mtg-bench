import SpellTemporaryBudget

open Aeneas Aeneas.Std mtg_engine
namespace SpellResource

/-- Total positive stat additions printed on the selected physical card.
    Jump grants a keyword but consumes no power/toughness credit. -/
def credit (c : cards.Card) : Nat :=
  if c.val = 42 then 3 else if c.val = 43 then 4 else if c.val = 45 then 2 else 0

def credits (cs : List cards.Card) : Nat := (cs.map credit).sum

theorem deck_credit (d : cards.Deck) : credits (Foundation.deckList d) ≤ 9 := by
  cases d <;> decide +kernel

theorem deck_power (d : cards.Deck) :
    ((Foundation.deckList d).map (fun c => TwoDeck.power c.val)).sum ≤ 120 := by
  cases d <;> decide +kernel

def nonland (c : cards.Card) : Nat :=
  if c.val = 0 ∨ c.val = 7 ∨ c.val = 19 ∨ c.val = 37 then 0 else 1

theorem deck_nonlands (d : cards.Deck) :
    ((Foundation.deckList d).map nonland).sum ≤ 24 := by
  cases d <;> decide +kernel

theorem board_nonlands (decks : Player → cards.Deck) (g : Game)
    (h : InteractionInventory.Conserved decks g) (p : Player) :
    ((TwoDeck.atPlayer g.seats (TwoDeck.player p)).board.val.map
      (fun p => nonland p.card)).sum ≤ 24 := by
  have eq := ((h p).map nonland).sum_eq
  have bound := deck_nonlands (decks p)
  rw [← eq] at bound
  simp [InteractionInventory.inventory,InteractionInventory.seatCards,List.map_map,
    Function.comp_def] at bound
  omega

theorem catalog_base_power (card : cards.Card) (hc : card.val < 52) :
    (Mana.facts card).power.val = TwoDeck.power card.val := by
  have all : ∀ i : Fin 52, ∀ f : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok f →
        f.power.val = TwoDeck.power i.val := by
    intro i f hf
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
      subst f <;> decide +kernel
  exact all ⟨card.val,hc⟩ (Mana.facts card) (Mana.catalog_facts_refines card hc)

theorem inventory_credit (decks : Player → cards.Deck) (g : Game)
    (h : InteractionInventory.Conserved decks g) (p : Player) :
    credits (InteractionInventory.inventory g p) ≤ 9 := by
  have eq := ((h p).map credit).sum_eq
  unfold credits
  rw [eq]
  exact deck_credit (decks p)

/-- A globally unique target receives an addition only once, even though the
    executable instruction scans both battlefield vectors. -/
theorem sum_single_add {α : Type} (xs : List α) (key : α → Nat) (value : α → Int)
    (id : Nat) (amount : Int) (unique : (xs.map key).Nodup) :
    (xs.map (fun p => value p + if key p = id then amount else 0)).sum =
      (xs.map value).sum + if id ∈ xs.map key then amount else 0 := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.nodup_cons] at unique
    have tail := ih unique.2
    by_cases hit : key p = id
    · have miss : id ∉ ps.map key := by simpa [hit] using unique.1
      simp [hit,miss,tail]
      omega
    · simp [hit,Ne.symm hit,tail,Int.add_assoc]

def objects (g : Game) : List Permanent :=
  g.seats.val[0].board.val ++ g.seats.val[1].board.val

def power (g : Game) : Int := ((objects g).map (fun p => p.temporary.power.val)).sum

def toughness (g : Game) : Int := ((objects g).map (fun p => p.temporary.toughness.val)).sum

theorem fresh_ids (g : Game) (fresh : InteractionIdentity.Fresh g) :
    ((objects g).map (fun p => p.id.val)).Nodup := by
  simpa [objects,InteractionIdentity.ids] using fresh.unique

theorem modified_power (g after : Game) (id : U8) (change : spells.Modification)
    (h : SpellModify.ModifiedGame g after change id) (fresh : InteractionIdentity.Fresh g) :
    power after = power g + if id.val ∈ (objects g).map (fun p => p.id.val) then change.power.val else 0 := by
  have unique := fresh_ids g fresh
  obtain ⟨b0,b1,h0,h1,rfl⟩ := h
  have mapped0 := congrArg (List.map TwoDeck.Permanent.temporaryPower) h0
  have mapped1 := congrArg (List.map TwoDeck.Permanent.temporaryPower) h1
  simp only [List.map_map,Function.comp_def,SpellModify.changed,TwoDeck.permanent,apply_ite] at mapped0 mapped1
  have values : ∀ p : Permanent, (if p.id = id then p.temporary.power.val + change.power.val else p.temporary.power.val) =
      p.temporary.power.val + if p.id.val = id.val then change.power.val else 0 := by
    intro p
    by_cases hit : p.id = id
    · simp [hit]
    · have miss : p.id.val ≠ id.val := fun eq => hit (UScalar.eq_of_val_eq eq)
      simp [hit,miss]
  simp only [values] at mapped0 mapped1
  have exactSum := sum_single_add (objects g) (fun p => p.id.val)
    (fun p => p.temporary.power.val) id.val change.power.val unique
  simpa [power,objects,SpellModify.withBoard,SpellDestroy.seatAt,Array.set_val_eq,
    mapped0,mapped1] using exactSum

theorem modified_toughness (g after : Game) (id : U8) (change : spells.Modification)
    (h : SpellModify.ModifiedGame g after change id) (fresh : InteractionIdentity.Fresh g) :
    toughness after = toughness g + if id.val ∈ (objects g).map (fun p => p.id.val) then change.toughness.val else 0 := by
  have unique := fresh_ids g fresh
  obtain ⟨b0,b1,h0,h1,rfl⟩ := h
  have mapped0 := congrArg (List.map TwoDeck.Permanent.temporaryToughness) h0
  have mapped1 := congrArg (List.map TwoDeck.Permanent.temporaryToughness) h1
  simp only [List.map_map,Function.comp_def,SpellModify.changed,TwoDeck.permanent,apply_ite] at mapped0 mapped1
  have values : ∀ p : Permanent, (if p.id = id then p.temporary.toughness.val + change.toughness.val else p.temporary.toughness.val) =
      p.temporary.toughness.val + if p.id.val = id.val then change.toughness.val else 0 := by
    intro p
    by_cases hit : p.id = id
    · simp [hit]
    · have miss : p.id.val ≠ id.val := fun eq => hit (UScalar.eq_of_val_eq eq)
      simp [hit,miss]
  simp only [values] at mapped0 mapped1
  have exactSum := sum_single_add (objects g) (fun p => p.id.val)
    (fun p => p.temporary.toughness.val) id.val change.toughness.val unique
  simpa [toughness,objects,SpellModify.withBoard,SpellDestroy.seatAt,Array.set_val_eq,
    mapped0,mapped1] using exactSum


def graveCredit (g : Game) : Nat :=
  credits g.seats.val[0].graveyard.val + credits g.seats.val[1].graveyard.val

/-- Credits are tied to the conserved physical inventory, not to an arbitrary
    limit on the number of actions or spells a player may choose. -/
theorem grave_credit_bound (decks : Player → cards.Deck) (g : Game)
    (h : InteractionInventory.Conserved decks g) : graveCredit g ≤ 18 := by
  have one := inventory_credit decks g h .One
  have two := inventory_credit decks g h .Two
  simp [InteractionInventory.inventory,InteractionInventory.seatCards,
    TwoDeck.atPlayer,TwoDeck.player,credits] at one two
  simp only [graveCredit,credits]
  omega

theorem board_base_power (decks : Player → cards.Deck) (g : Game)
    (h : InteractionInventory.Conserved decks g) (p : Player) :
    ((TwoDeck.atPlayer g.seats (TwoDeck.player p)).board.val.map
      (fun p => TwoDeck.power p.card.val)).sum ≤ 120 := by
  have eq := ((h p).map (fun c => TwoDeck.power c.val)).sum_eq
  have bound := deck_power (decks p)
  rw [← eq] at bound
  simp [InteractionInventory.inventory,InteractionInventory.seatCards,List.map_map,
    Function.comp_def] at bound
  omega

structure Budget (g : Game) : Prop where
  nonnegative : ∀ p ∈ objects g, 0 ≤ p.temporary.power.val ∧ 0 ≤ p.temporary.toughness.val
  power : power g ≤ graveCredit g
  toughness : toughness g ≤ graveCredit g

theorem opening (decks : Fin 2 → cards.Deck) (g : Game)
    (h : OpeningInvariant.Inv decks g) : Budget g := by
  have b0 := (h.seats 0).board
  have b1 := (h.seats 1).board
  simp [OpeningRound.get] at b0 b1
  constructor <;> simp [objects,power,toughness,b0,b1]

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Budget g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  intro g h
  exact opening (OpeningRound.get decks) g h

theorem sum_sublist {α : Type} (before after : List α) (value : α → Int)
    (sub : after.Sublist before) (positive : ∀ p ∈ before, 0 ≤ value p) :
    (after.map value).sum ≤ (before.map value).sum := by
  apply (sub.map value).sum_le_sum
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact positive p hp

theorem member_le_sum {α : Type} (ps : List α) (value : α → Int) (p : α)
    (hp : p ∈ ps) (positive : ∀ p ∈ ps, 0 ≤ value p) :
    value p ≤ (ps.map value).sum := by
  simpa using sum_sublist ps [p] value (List.singleton_sublist.mpr hp) positive

theorem bounded (decks : Player → cards.Deck) (g : Game)
    (inventory : InteractionInventory.Conserved decks g) (budget : Budget g) :
    SpellTemporaryBounds.Bounded 18 g := by
  have cap := grave_credit_bound decks g inventory
  intro i p hp
  have mem : p ∈ objects g := by
    fin_cases i <;> simp only [objects,List.mem_append]
    · exact Or.inl hp
    · exact Or.inr hp
  have nonneg := budget.nonnegative p mem
  have pow := member_le_sum (objects g) (fun p => p.temporary.power.val) p mem
    (fun p hp => (budget.nonnegative p hp).1)
  have tough := member_le_sum (objects g) (fun p => p.temporary.toughness.val) p mem
    (fun p hp => (budget.nonnegative p hp).2)
  have bp := budget.power
  have bt := budget.toughness
  simp only [power,toughness] at bp bt
  simp only [SpellTemporaryBounds.Stats]
  omega

/-- Aggregate effective power, unlike a per-object five-power assumption,
    remains valid after any combination of the selected temporary spells. -/
theorem board_effective_power (decks : Player → cards.Deck) (g : Game)
    (inventory : InteractionInventory.Conserved decks g) (budget : Budget g) (player : Player) :
    ((TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val.map
      (fun p => (TwoDeck.power p.card.val : Int) + p.temporary.power.val)).sum ≤ 138 := by
  have base := board_base_power decks g inventory player
  have cap := grave_credit_bound decks g inventory
  have sub : (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val.Sublist (objects g) := by
    cases player
    · exact List.sublist_append_left _ _
    · exact List.sublist_append_right _ _
  have temp := sum_sublist (objects g) _ (fun p => p.temporary.power.val) sub
    (fun p hp => (budget.nonnegative p hp).1)
  have bp := budget.power
  simp only [power] at bp
  rw [List.sum_map_add]
  have castbase : ((TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val.map
      (fun p => (TwoDeck.power p.card.val : Int))).sum ≤ 120 := by
    have castsum : ∀ ps : List Permanent,
        (ps.map (fun p => (TwoDeck.power p.card.val : Int))).sum =
          ((ps.map (fun p => TwoDeck.power p.card.val)).sum : Nat) := by
      intro ps
      induction ps with
      | nil => simp
      | cons p ps ih => simp [ih]
    rw [castsum]
    exact_mod_cast base
  omega

#print axioms board_effective_power
#print axioms bounded

#print axioms initialized
#print axioms modified_toughness
#print axioms board_base_power

#print axioms modified_power
#print axioms inventory_credit
end SpellResource
