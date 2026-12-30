import SharedLandMenu
import InteractionLandMenu

open Aeneas Aeneas.Std mtg_engine
namespace SharedLandCatalog

/-- Every land in the actual extracted expanded catalog has an intrinsic
basic-mana definition; this is not inferred for arbitrary loaded programs. -/
theorem basic (card : cards.Card) (registered : card.val < 60)
    (land : InteractionLandMenu.land card = true) :
    ∃ color, (Mana.facts card).ability = .BasicMana color := by
  have all : ∀ i : Fin 60, ∀ facts : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok facts →
      facts.card_type = .BasicLand → ∃ color, facts.ability = .BasicMana color := by
    intro i facts hf
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
      subst facts <;> simp
  have typed : (Mana.facts card).card_type = .BasicLand := by
    cases kind : (Mana.facts card).card_type <;> simp_all [InteractionLandMenu.land]
  exact all ⟨card.val,registered⟩ (Mana.facts card)
    (Mana.expanded_facts_refines card registered) typed

#print axioms basic
end SharedLandCatalog
