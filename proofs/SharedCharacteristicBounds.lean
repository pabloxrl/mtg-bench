import SharedBoardRegistry
import SharedObjectBounds

open Aeneas Aeneas.Std mtg_engine
namespace SharedCharacteristicBounds

theorem catalog_toughness (card : cards.Card) (registered : card.val < 60) :
    (Mana.facts card).toughness.val ≤ 7 := by
  have all : ∀ i : Fin 60, ∀ facts : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok facts → facts.toughness.val ≤ 7 := by
    intro i facts hf
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
      subst facts <;> decide +kernel
  exact all ⟨card.val,registered⟩ (Mana.facts card) (Mana.expanded_facts_refines card registered)

theorem printed (p : Permanent) (registered : p.card.val < 60) :
    (PermanentToughness.printed p).val ≤ 7 := by
  have base := catalog_toughness p.card registered
  cases token : p.token <;> simp [PermanentToughness.printed,token] <;> exact base

/-- Counter and temporary additions are distinct terms in both Rust I16
arithmetic steps; token printed toughness is independent of origin. -/
theorem toughness (p : Permanent) (registered : p.card.val < 60)
    (counters : p.plus_one_counters.val ≤ 320)
    (temporary : 0 ≤ p.temporary.toughness.val ∧ p.temporary.toughness.val ≤ 320) :
    PermanentToughness.Bounds p ∧ 0 ≤ PermanentToughness.effective p ∧
      PermanentToughness.effective p ≤ 647 := by
  have base := printed p registered
  unfold PermanentToughness.effective
  refine ⟨⟨by omega,by omega,by omega,by unfold PermanentToughness.effective; omega⟩,by omega,by omega⟩

#print axioms catalog_toughness
#print axioms toughness
end SharedCharacteristicBounds
