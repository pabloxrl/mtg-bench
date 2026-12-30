import SharedTriggerRegistry
import ActivatedTargets

open Aeneas Aeneas.Std mtg_engine
namespace SharedTriggerShape

theorem catalog (card : cards.Card) (registered : card.val < 60) (ability : triggers.Ability)
    (definition : (Mana.facts card).ability = .Triggered ability) :
    ability.program.targets = .None ∨ ∃ filter, ability.program.targets = .One filter := by
  have all : ∀ i : Fin 60, ∀ facts : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok facts →
      ∀ a, facts.ability = .Triggered a →
        a.program.targets = .None ∨ ∃ filter, a.program.targets = .One filter := by
    intro i facts hf a definition
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
      subst facts <;> simp at definition
    all_goals subst a; simp
  exact all ⟨card.val,registered⟩ (Mana.facts card) (Mana.expanded_facts_refines card registered) ability definition

theorem captured (entry : triggers.Captured) (valid : SharedTriggerRegistry.Captured entry) :
    entry.program.targets = .None ∨ ∃ filter, entry.program.targets = .One filter := by
  obtain ⟨registered,ability,definition,event,program⟩ := valid
  rw [← program]
  exact catalog entry.source.card registered ability definition

theorem count (choices : spells.TargetChoices) (targets : List Target) (bound : targets.length ≤ 482) :
    (ActivatedTargets.selectedList choices targets).length ≤ 482 := by
  cases choices <;> simp [ActivatedTargets.selectedList] <;> omega

#print axioms captured
end SharedTriggerShape
