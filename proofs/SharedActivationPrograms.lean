import ActivatedRegistry
import SharedSourcePrograms
import TokenCapacity
import CounterCapacity

open Aeneas Aeneas.Std mtg_engine
namespace SharedActivationPrograms
open ActivatedRegistry

theorem program_shape (card : cards.Card) (hc : card.val < 60) :
    ∀ ability program, (Mana.facts card).ability = .Activated ability →
      ability.effect = .Program program → SelectedProgram program := by
  have all : ∀ i : Fin 60, ∀ facts : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok facts →
      ∀ ability program, facts.ability = .Activated ability →
        ability.effect = .Program program → SelectedProgram program := by
    intro i facts hf
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
      subst facts <;> simp only [registry.Ability.Activated.injEq, reduceCtorEq, false_implies, implies_true]
    all_goals
      intro ability program hab he
      subst ability
      cases he <;> simp [SelectedProgram]
  exact all ⟨card.val,hc⟩ (Mana.facts card) (Mana.expanded_facts_refines card hc)

theorem credits (card : cards.Card) (registered : card.val < 60)
    (ability : activated.Ability) (program : spells.Program)
    (definition : (Mana.facts card).ability = .Activated ability)
    (effect : ability.effect = .Program program) :
    TokenCapacity.program program = 0 ∧ CounterCapacity.program program = 0 := by
  obtain ⟨tail,damage | draw⟩ := program_shape card registered ability program definition effect
  · simp [TokenCapacity.program,TokenCapacity.instruction,CounterCapacity.program,CounterCapacity.instruction,tail,damage.2]
  · simp [TokenCapacity.program,TokenCapacity.instruction,CounterCapacity.program,CounterCapacity.instruction,tail,draw.2]

theorem program_cost (card : cards.Card) (hc : card.val < 60) :
    ∀ ability program, (Mana.facts card).ability = .Activated ability →
      ability.effect = .Program program → ability.cost.tap = true ∨ 0 < ability.cost.mana.generic.val := by
  have all : ∀ i : Fin 60, ∀ facts : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok facts →
      ∀ ability program, facts.ability = .Activated ability →
        ability.effect = .Program program → ability.cost.tap = true ∨ 0 < ability.cost.mana.generic.val := by
    intro i facts hf
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
      subst facts <;> simp only [registry.Ability.Activated.injEq,reduceCtorEq,false_implies,implies_true]
    all_goals
      intro ability program eq effect
      subst ability
      cases effect <;> simp
  exact all ⟨card.val,hc⟩ (Mana.facts card) (Mana.expanded_facts_refines card hc)


/-- The expanded definitions add no new activated templates. This reduction
allows reuse of the checked payment semantics while target boards expand. -/
theorem legacy_handle (card : cards.Card) (registered : card.val < 60)
    (ability : activated.Ability) (definition : (Mana.facts card).ability = .Activated ability) : card.val < 52 := by
  have all : ∀ i : Fin 60, ∀ facts : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok facts →
      ∀ a, facts.ability = .Activated a → i.val < 52 := by
    intro i facts hf a ha
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
      subst facts <;> simp at ha ⊢
  exact all ⟨card.val,registered⟩ (Mana.facts card) (Mana.expanded_facts_refines card registered) ability definition

#print axioms legacy_handle
#print axioms program_cost
#print axioms program_shape
#print axioms credits
end SharedActivationPrograms
