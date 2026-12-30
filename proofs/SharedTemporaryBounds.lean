import SharedInventory
import SpellResource

open Aeneas Aeneas.Std mtg_engine
namespace SharedTemporaryBounds
open SpellResource

theorem inventory_credit (decks : Player → cards.Deck) (g : Game)
    (conserved : SharedInventory.Conserved decks g) (player : Player) :
    credits (SharedInventory.inventory g player) ≤ 9 := by
  have same := ((conserved player).map credit).sum_eq
  unfold credits
  rw [same]
  exact deck_credit (decks player)

/-- Physical inventory bounds spell credits; token provenance is not counted
as another copy of a spell that could have supplied a temporary modification. -/
theorem grave_credit (decks : Player → cards.Deck) (g : Game)
    (conserved : SharedInventory.Conserved decks g) : graveCredit g ≤ 18 := by
  have one := inventory_credit decks g conserved .One
  have two := inventory_credit decks g conserved .Two
  simp [SharedInventory.inventory,SpellDestroy.seatInventory,TwoDeck.atPlayer,
    TwoDeck.player,credits] at one two
  simp only [graveCredit,credits]
  omega

theorem bounded (decks : Player → cards.Deck) (g : Game)
    (conserved : SharedInventory.Conserved decks g) (budget : Budget g) :
    SpellTemporaryBounds.Bounded 18 g := by
  have cap := grave_credit decks g conserved
  intro i p hp
  have member : p ∈ objects g := by
    fin_cases i <;> simp only [objects,List.mem_append]
    · exact Or.inl hp
    · exact Or.inr hp
  have nonneg := budget.nonnegative p member
  have pow := member_le_sum (objects g) (fun p => p.temporary.power.val) p member
    (fun p hp => (budget.nonnegative p hp).1)
  have tough := member_le_sum (objects g) (fun p => p.temporary.toughness.val) p member
    (fun p hp => (budget.nonnegative p hp).2)
  have bp := budget.power
  have bt := budget.toughness
  simp only [power,toughness] at bp bt
  simp only [SpellTemporaryBounds.Stats]
  omega

theorem board_power (decks : Player → cards.Deck) (g : Game)
    (conserved : SharedInventory.Conserved decks g) (budget : Budget g) (player : Player) :
    ((TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val.map
      (fun p => p.temporary.power.val.toNat)).sum ≤ 18 := by
  have cap := grave_credit decks g conserved
  have sub : (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val.Sublist (objects g) := by
    cases player
    · exact List.sublist_append_left _ _
    · exact List.sublist_append_right _ _
  have bound := sum_sublist (objects g) _ (fun p => p.temporary.power.val) sub
    (fun p hp => (budget.nonnegative p hp).1)
  have cast : ∀ ps : List Permanent, (∀ p ∈ ps, 0 ≤ p.temporary.power.val) →
      (↑((ps.map (fun p => p.temporary.power.val.toNat)).sum : Nat) : Int) =
        (ps.map (fun p => p.temporary.power.val)).sum := by
    intro ps
    induction ps with
    | nil => simp
    | cons p ps ih =>
      intro nonnegative
      have tail := ih (fun q hq => nonnegative q (by simp [hq]))
      simp only [List.map_cons,List.sum_cons,Nat.cast_add]
      rw [tail,Int.toNat_of_nonneg (nonnegative p (by simp))]
  have same := cast (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val
    (fun p hp => (budget.nonnegative p (sub.subset hp)).1)
  have total := budget.power
  unfold power at total
  omega

#print axioms bounded
#print axioms board_power
end SharedTemporaryBounds
