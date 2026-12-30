import SharedTemporaryProgram
import PermanentKeywords

open Aeneas Aeneas.Std mtg_engine
namespace SharedSourcePrograms

/-- Stack programs must originate in the immutable source definition; an
arbitrary program cannot be paired with an unrelated creature's characteristics. -/
def AbilitySource (card : cards.Card) (program : spells.Program) : Prop :=
  (∃ ability : triggers.Ability, (Mana.facts card).ability = .Triggered ability ∧ ability.program = program) ∨
  (∃ ability : activated.Ability, (Mana.facts card).ability = .Activated ability ∧ ability.effect = .Program program)

def Source (card : cards.Card) (program : spells.Program) : Prop :=
  (Mana.facts card).ability = .Spell program ∨ AbilitySource card program

theorem activated (card : cards.Card) (registered : card.val < 60)
    (ability : activated.Ability) (program : spells.Program)
    (definition : (Mana.facts card).ability = .Activated ability)
    (effect : ability.effect = .Program program) :
    SharedTemporaryProgram.Safe program ∧ SharedTemporaryProgram.charge program = 0 := by
  have all : ∀ i : Fin 60, ∀ facts : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok facts →
      ∀ ability program, facts.ability = .Activated ability → ability.effect = .Program program →
        SharedTemporaryProgram.Safe program ∧ SharedTemporaryProgram.charge program = 0 := by
    intro i facts hf candidate effectProgram hcandidate hexec
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
      subst facts <;> simp at hcandidate
    all_goals subst candidate
    all_goals simp at hexec
    all_goals subst effectProgram
    all_goals simp_all [SharedTemporaryProgram.Safe,SharedTemporaryInstruction.Safe,
      SharedTemporaryProgram.charge,SpellResourceInstruction.charge]
  exact all ⟨card.val,registered⟩ (Mana.facts card) (Mana.expanded_facts_refines card registered)
    ability program definition effect

theorem ability_safe (card : cards.Card) (registered : card.val < 60) (program : spells.Program)
    (source : AbilitySource card program) :
    SharedTemporaryProgram.Safe program ∧ SharedTemporaryProgram.charge program = 0 := by
  rcases source with ⟨ability,definition,rfl⟩ | ⟨ability,definition,effect⟩
  · exact SharedTemporaryProgram.trigger_catalog card registered ability definition
  · exact activated card registered ability program definition effect

theorem safe (card : cards.Card) (registered : card.val < 60) (program : spells.Program)
    (source : Source card program) : SharedTemporaryProgram.Safe program := by
  rcases source with ordinary | ⟨ability,definition,rfl⟩ | ⟨ability,definition,effect⟩
  · exact (SharedTemporaryProgram.ordinary_catalog card registered program ordinary).1
  · exact (SharedTemporaryProgram.trigger_catalog card registered ability definition).1
  · exact (activated card registered ability program definition effect).1

/-- Every admitted program-bearing source has no intrinsic trample. In
particular, token origins cannot provide a creature keyword through provenance. -/
theorem no_intrinsic_trample (card : cards.Card) (registered : card.val < 60)
    (program : spells.Program) (source : Source card program) : TwoDeck.trample card.val = false := by
  have actual : cards.Card.keywords card = .ok keywords.Keywords.NONE := by
    unfold cards.Card.keywords
    rw [Mana.expanded_facts_refines card registered]
    simp only [bind_ok]
    rcases source with ordinary | ⟨ability,definition,_⟩ | ⟨ability,definition,_⟩
    · rw [ordinary]
    · rw [definition]
    · rw [definition]
  have same := Result.ok_injective ((Keywords.expanded_characteristics_refines card registered).symm.trans actual)
  have property := congrArg keywords.Keywords.trample same
  simpa only [Keywords.characteristics,keywords.Keywords.NONE] using property

#print axioms ability_safe
#print axioms activated
#print axioms safe
#print axioms no_intrinsic_trample
end SharedSourcePrograms
