import Mana
open Aeneas Aeneas.Std mtg_engine
namespace DamageCatalog
/-- The expanded registry adds no legacy Damage templates. Dispatch bounds are
proved from the definition, rather than inferred from the deck's broader IDs. -/
theorem legacy (card : cards.Card) (hc : card.val < 60) (first second : U16)
    (ability : (Mana.facts card).ability = .Damage first second) : card.val < 52 := by
  have all : ∀ i : Fin 60, ∀ facts : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok facts →
      facts.ability = .Damage first second → i.val < 52 := by
    intro i facts hf
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
      subst facts <;> simp
  exact all ⟨card.val,hc⟩ (Mana.facts card) (Mana.expanded_facts_refines card hc) ability
#print axioms legacy
end DamageCatalog
