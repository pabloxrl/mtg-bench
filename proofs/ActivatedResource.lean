import ActivatedBoardFrames
import SpellResource

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedResource
open SpellResource

theorem inventory_credit (decks : Player → cards.Deck) (g : Game)
    (h : ActivatedInventory.Conserved decks g) (p : Player) :
    credits (ActivatedInventory.inventory g p) ≤ 9 := by
  have eq := ((h p).map credit).sum_eq
  unfold credits
  rw [eq]
  exact deck_credit (decks p)


theorem grave_credit_bound (decks : Player → cards.Deck) (g : Game)
    (h : ActivatedInventory.Conserved decks g) : graveCredit g ≤ 18 := by
  have one := inventory_credit decks g h .One
  have two := inventory_credit decks g h .Two
  simp [ActivatedInventory.inventory,InteractionInventory.seatCards,
    TwoDeck.atPlayer,TwoDeck.player,credits] at one two
  simp only [graveCredit,credits]
  omega


theorem board_base_power (decks : Player → cards.Deck) (g : Game)
    (h : ActivatedInventory.Conserved decks g) (p : Player) :
    ((TwoDeck.atPlayer g.seats (TwoDeck.player p)).board.val.map
      (fun p => TwoDeck.power p.card.val)).sum ≤ 120 := by
  have eq := ((h p).map (fun c => TwoDeck.power c.val)).sum_eq
  have bound := deck_power (decks p)
  rw [← eq] at bound
  simp [ActivatedInventory.inventory,InteractionInventory.seatCards,List.map_map,
    Function.comp_def] at bound
  omega


theorem bounded (decks : Player → cards.Deck) (g : Game)
    (inventory : ActivatedInventory.Conserved decks g) (budget : Budget g) :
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


theorem board_effective_power (decks : Player → cards.Deck) (g : Game)
    (inventory : ActivatedInventory.Conserved decks g) (budget : Budget g) (player : Player) :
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


#print axioms bounded
#print axioms board_effective_power
end ActivatedResource
