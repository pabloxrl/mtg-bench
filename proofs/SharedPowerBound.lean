import SharedRecipeResources
import SharedInventory
import SharedObjectBounds
import PermanentPower

open Aeneas Aeneas.Std mtg_engine
namespace SharedPowerBound
noncomputable section

def excess (card : cards.Card) : Nat := TwoDeck.power card.val - 1
def physicalExcess (p : Permanent) : Nat := if p.token.isSome then 0 else excess p.card

theorem recipe (deck : cards.Deck) : (Foundation.deckList deck |>.map excess).sum ≤ 60 := by
  cases deck <;> decide +kernel

theorem filter_sum (ps : List Permanent) :
    (ps.map physicalExcess).sum =
      ((ps.filter (fun p => p.token.isNone)).map (fun p => excess p.card)).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih => cases token : p.token <;> simp [physicalExcess,token,ih]

theorem inventory (decks : Player → cards.Deck) (g : Game)
    (conserved : SharedInventory.Conserved decks g) (player : Player) :
    ((TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val.map physicalExcess).sum ≤ 60 := by
  have same := ((conserved player).map excess).sum_eq
  have bound := recipe (decks player)
  rw [← same] at bound
  simp only [SharedInventory.inventory,SpellDestroy.seatInventory,List.map_append,List.sum_append,
    List.map_map,Function.comp_def] at bound
  rw [filter_sum]
  omega

theorem permanent (p : Permanent) (registered : p.card.val < 60)
    (nonnegative : 0 ≤ p.temporary.power.val) :
    (PermanentPower.effective p).toNat ≤
      1 + physicalExcess p + p.plus_one_counters.val + p.temporary.power.val.toNat := by
  have base := PermanentPower.catalog p.card registered
  have one : (1#u16).val = 1 := rfl
  cases token : p.token <;>
    simp only [PermanentPower.effective,PermanentPower.printed,physicalExcess,token,
      Option.isSome_none,Option.isSome_some,Bool.false_eq_true,ite_false,ite_true,excess,base, one]
  all_goals omega

theorem sum (ps : List Permanent)
    (registered : ∀ p ∈ ps, p.card.val < 60)
    (nonnegative : ∀ p ∈ ps, 0 ≤ p.temporary.power.val) :
    (ps.map (fun p => (PermanentPower.effective p).toNat)).sum ≤
      ps.length + (ps.map physicalExcess).sum + (ps.map (fun p => p.plus_one_counters.val)).sum +
        (ps.map (fun p => p.temporary.power.val.toNat)).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have head := permanent p (registered p (by simp)) (nonnegative p (by simp))
    have tail := ih (fun q hq => registered q (by simp [hq])) (fun q hq => nonnegative q (by simp [hq]))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

/-- This bound uses physical inventory only for printed excess power. Token
objects and persistent counters have their own initialized resource bounds. -/
theorem seat (decks : Player → cards.Deck) (g : Game)
    (conserved : SharedInventory.Conserved decks g) (fresh : InteractionIdentity.Fresh g)
    (budget : SharedRecipeResources.Budget g) (player : Player)
    (registered : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val, p.card.val < 60)
    (nonnegative : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val, 0 ≤ p.temporary.power.val)
    (temporary : ((TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val.map
      (fun p => p.temporary.power.val.toNat)).sum ≤ 18) :
    ((TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val.map
      (fun p => (PermanentPower.effective p).toNat)).sum ≤ 214 := by
  have ids := fresh.unique.length_le_of_subset (show InteractionIdentity.ids g ⊆ List.range g.next_id.val from
    fun id member => List.mem_range.mpr (fresh.below id member))
  simp only [InteractionIdentity.ids,List.length_append,List.length_map,List.length_range] at ids
  have excessBound := inventory decks g conserved player
  have total := sum _ registered nonnegative
  have counters : (g.seats[0].board.val.map (fun p => p.plus_one_counters.val)).sum +
      (g.seats[1].board.val.map (fun p => p.plus_one_counters.val)).sum ≤ 16 := by
    change (g.seats.val[0].board.val.map (fun p => p.plus_one_counters.val)).sum +
      (g.seats.val[1].board.val.map (fun p => p.plus_one_counters.val)).sum ≤ 16
    have bound := budget.2
    unfold CounterCapacity.used at bound
    omega
  have allocated := budget.1
  cases player <;> simp only [TwoDeck.player,TwoDeck.atPlayer] at temporary excessBound total ⊢ <;> omega

#print axioms inventory
#print axioms seat
end
end SharedPowerBound
