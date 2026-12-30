import SharedRecipeCore
import SharedCharacteristicBounds
import PermanentKeywords

open Aeneas Aeneas.Std mtg_engine
namespace SharedCombatCharacteristics

theorem catalog_power (card : cards.Card) (registered : card.val < 60) :
    (Mana.facts card).power.val ≤ 7 := by
  have all : ∀ i : Fin 60, ∀ facts : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok facts → facts.power.val ≤ 7 := by
    intro i facts hf
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
      subst facts <;> decide +kernel
  exact all ⟨card.val,registered⟩ (Mana.facts card) (Mana.expanded_facts_refines card registered)

theorem counter (g : Game) (budget : SharedRecipeResources.Budget g)
    (i : Fin 2) (p : Permanent) (member : p ∈ g.seats.val[i.val].board.val) :
    p.plus_one_counters.val ≤ 16 := by
  have one : p.plus_one_counters.val ≤
      (g.seats.val[i.val].board.val.map (fun q => q.plus_one_counters.val)).sum := by
    apply List.single_le_sum (fun n _ => Nat.zero_le n)
    exact List.mem_map.mpr ⟨p,member,rfl⟩
  have bound := budget.2
  unfold CounterCapacity.used at bound
  fin_cases i <;> simp at one <;> omega

theorem power_bounds (p : Permanent) (registered : p.card.val < 60)
    (counters : p.plus_one_counters.val ≤ 16)
    (temporary : 0 ≤ p.temporary.power.val ∧ p.temporary.power.val ≤ 18) :
    PermanentPower.Bounds p ∧ (PermanentPower.effective p).toNat ≤ 41 := by
  have base : (PermanentPower.printed p).val ≤ 7 := by
    have bound := catalog_power p.card registered
    cases token : p.token <;> simp [PermanentPower.printed,token] <;> exact bound
  have nonnegative : 0 ≤ PermanentPower.effective p := by unfold PermanentPower.effective; omega
  refine ⟨⟨by omega,by omega,by omega,?_⟩,?_⟩
  · unfold PermanentPower.effective; omega
  · unfold PermanentPower.effective; omega

@[step] theorem combat_power (decks : Player → cards.Deck) (g : Game)
    (core : SharedRecipeCore.Core decks g) (i : Fin 2) (p : Permanent)
    (member : p ∈ g.seats.val[i.val].board.val) :
    Permanent.combat_power p ⦃ r =>
      r.val = TwoDeck.combatPower (TwoDeck.permanent p) ∧ r.val ≤ 41 ⦄ := by
  have temporary := SharedTemporaryBounds.bounded decks g core.inventory core.temporary i p member
  have bound := power_bounds p (core.board i p member) (counter g core.recipe i p member)
    ⟨temporary.1,temporary.2.1⟩
  apply WP.spec_mono (PermanentPower.combat p (core.board i p member) bound.1)
  intro r value
  exact ⟨value.trans (PermanentPower.abstract p (core.board i p member)),value ▸ bound.2⟩

#print axioms counter
#print axioms power_bounds
#print axioms combat_power
end SharedCombatCharacteristics
