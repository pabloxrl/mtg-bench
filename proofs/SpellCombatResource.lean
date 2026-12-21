import SpellResource
import AdvancedBudget

open Aeneas Aeneas.Std mtg_engine
namespace SpellCombatResource

/-- The runtime combat budget follows from physical card conservation and the
    credit charged to resolved temporary spells. -/
theorem power_sum (decks : Player → cards.Deck) (g : Game)
    (inventory : InteractionInventory.Conserved decks g) (budget : SpellResource.Budget g)
    (player : Player) :
    ((AdvancedSurvivors.board g player).val.map AdvancedBudget.effectivePower).sum ≤ 200 := by
  have cap := SpellResource.board_effective_power decks g inventory budget player
  have positive : ∀ p ∈ (AdvancedSurvivors.board g player).val,
      0 ≤ (TwoDeck.power p.card.val : Int) + p.temporary.power.val := by
    intro p hp
    have mem : p ∈ SpellResource.objects g := by
      cases player
      · exact List.mem_append_left _ hp
      · exact List.mem_append_right _ hp
    have := (budget.nonnegative p mem).1
    omega
  have castsum : ∀ ps : List Permanent,
      (∀ p ∈ ps, 0 ≤ (TwoDeck.power p.card.val : Int) + p.temporary.power.val) →
      ((ps.map AdvancedBudget.effectivePower).sum : Int) =
        (ps.map (fun p => (TwoDeck.power p.card.val : Int) + p.temporary.power.val)).sum := by
    intro ps h
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have hp := h p (by simp)
      have tail := ih (fun q hq => h q (by simp [hq]))
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,AdvancedBudget.effectivePower]
      rw [Int.toNat_of_nonneg hp,tail]
  have eq := castsum (AdvancedSurvivors.board g player).val positive
  change ((AdvancedSurvivors.board g player).val.map
    (fun p => (TwoDeck.power p.card.val : Int) + p.temporary.power.val)).sum ≤ 138 at cap
  omega

#print axioms power_sum
end SpellCombatResource
