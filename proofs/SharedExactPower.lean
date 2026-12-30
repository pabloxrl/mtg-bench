import SharedExactAllocation

open Aeneas Aeneas.Std mtg_engine
namespace SharedExactPower
noncomputable section
open SharedPowerBound

set_option maxHeartbeats 2000000 in
/-- The selected recipe cannot simultaneously have maximum token production
and maximum printed excess power. This fact is checked on all actual decks. -/
theorem recipe (deck : cards.Deck) :
    SharedExactAllocation.allocation deck +
      (Foundation.deckList deck |>.map excess).sum ≤ 100 := by
  cases deck <;> decide +kernel

theorem inventory_exact (decks : Player → cards.Deck) (g : Game)
    (conserved : SharedInventory.Conserved decks g) (player : Player) :
    ((TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val.map physicalExcess).sum ≤
      (Foundation.deckList (decks player) |>.map excess).sum := by
  have same := ((conserved player).map excess).sum_eq
  simp only [SharedInventory.inventory,SpellDestroy.seatInventory,List.map_append,List.sum_append,
    List.map_map,Function.comp_def] at same
  rw [filter_sum]
  omega

theorem seat (decks : Player → cards.Deck) (g : Game)
    (conserved : SharedInventory.Conserved decks g) (fresh : InteractionIdentity.Fresh g)
    (budget : SharedExactAllocation.Budget decks g) (player : Player)
    (registered : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val, p.card.val < 60)
    (nonnegative : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val, 0 ≤ p.temporary.power.val)
    (temporary : ((TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val.map
      (fun p => p.temporary.power.val.toNat)).sum ≤ 18) :
    ((TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val.map
      (fun p => (PermanentPower.effective p).toNat)).sum ≤ 194 := by
  have ids := fresh.unique.length_le_of_subset (show InteractionIdentity.ids g ⊆ List.range g.next_id.val from
    fun id member => List.mem_range.mpr (fresh.below id member))
  simp only [InteractionIdentity.ids,List.length_append,List.length_map,List.length_range] at ids
  have excessBound := inventory_exact decks g conserved player
  have combined := recipe (decks player)
  have other := SharedRecipeResources.deck_tokens (decks (Foundation.other player))
  have total := sum _ registered nonnegative
  have counters : (g.seats[0].board.val.map (fun p => p.plus_one_counters.val)).sum +
      (g.seats[1].board.val.map (fun p => p.plus_one_counters.val)).sum ≤ 16 := by
    change (g.seats.val[0].board.val.map (fun p => p.plus_one_counters.val)).sum +
      (g.seats.val[1].board.val.map (fun p => p.plus_one_counters.val)).sum ≤ 16
    have bound := budget.2
    unfold CounterCapacity.used at bound
    omega
  have allocated := budget.1
  unfold SharedExactAllocation.limit at allocated
  unfold SharedExactAllocation.allocation at allocated
  unfold SharedExactAllocation.allocation at combined
  cases player <;> simp only [Foundation.other] at other
  all_goals
  simp only [TwoDeck.player,TwoDeck.atPlayer] at temporary excessBound total ⊢ <;> omega

#print axioms recipe
#print axioms seat
end
end SharedExactPower
