import ActivatedMana
import SpellRegistry
import SpellCounterBound

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedRegistry

/-- The selected non-mana activation pool has one instruction per ability.
    Additional valid interpreter programs are not implied by this catalog lemma. -/
def SelectedProgram (program : spells.Program) : Prop :=
  program.second = none ∧
    ((program.targets = .One .AnyTarget ∧
      program.first = .Damage .ThisSpell .First (.Fixed 1#u16)) ∨
     (program.targets = .None ∧
      program.first = .Draw .Controller (.Fixed 1#u16)))

theorem no_allocation (program : spells.Program) (h : SelectedProgram program) :
    SpellNoAllocation.Program program := by
  rcases h with ⟨tail,damage | draw⟩
  · simp [SpellNoAllocation.Program,SpellNoAllocation.Instruction,tail,damage.2]
  · simp [SpellNoAllocation.Program,SpellNoAllocation.Instruction,tail,draw.2]

theorem no_counters (program : spells.Program) (h : SelectedProgram program) :
    SpellCounterBound.Program program := by
  rcases h with ⟨tail,damage | draw⟩
  · simp [SpellCounterBound.Program,SpellCounterBound.Instruction,tail,damage.2]
  · simp [SpellCounterBound.Program,SpellCounterBound.Instruction,tail,draw.2]

theorem program_shape (card : cards.Card) (hc : card.val < 52) :
    ∀ ability program, (Mana.facts card).ability = .Activated ability →
      ability.effect = .Program program → SelectedProgram program := by
  have all : ∀ i : Fin 52, ∀ facts : cards.Facts,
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
  exact all ⟨card.val,hc⟩ (Mana.facts card) (Mana.catalog_facts_refines card hc)

theorem valid (card : cards.Card) (hc : card.val < 52) :
    ∀ ability, (Mana.facts card).ability = .Activated ability →
      activated.Ability.valid ability = .ok true := by
  have all : ∀ i : Fin 52, ∀ facts : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok facts →
      ∀ ability, facts.ability = .Activated ability → activated.Ability.valid ability = .ok true := by
    intro i facts hf
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
      subst facts <;> simp only [registry.Ability.Activated.injEq,reduceCtorEq,false_implies,implies_true]
    all_goals
      intro ability eq
      subst ability
      first
      | simpa [activated.Card.activation,cards.Card.facts,cards.CATALOG,Array.index_usize,WP.spec_ok] using (ActivatedMana.registry_valid (0 : Fin 6))
      | simpa [activated.Card.activation,cards.Card.facts,cards.CATALOG,Array.index_usize,WP.spec_ok] using (ActivatedMana.registry_valid (1 : Fin 6))
      | simpa [activated.Card.activation,cards.Card.facts,cards.CATALOG,Array.index_usize,WP.spec_ok] using (ActivatedMana.registry_valid (2 : Fin 6))
      | simpa [activated.Card.activation,cards.Card.facts,cards.CATALOG,Array.index_usize,WP.spec_ok] using (ActivatedMana.registry_valid (3 : Fin 6))
      | simpa [activated.Card.activation,cards.Card.facts,cards.CATALOG,Array.index_usize,WP.spec_ok] using (ActivatedMana.registry_valid (4 : Fin 6))
      | simpa [activated.Card.activation,cards.Card.facts,cards.CATALOG,Array.index_usize,WP.spec_ok] using (ActivatedMana.registry_valid (5 : Fin 6))
  exact all ⟨card.val,hc⟩ (Mana.facts card) (Mana.catalog_facts_refines card hc)

theorem mana_shape (card : cards.Card) (hc : card.val < 52) :
    ∀ ability kind amount, (Mana.facts card).ability = .Activated ability →
      ability.effect = .Mana kind amount → ability = ActivatedMana.basic 4#u8 := by
  have all : ∀ i : Fin 52, ∀ facts : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok facts →
      ∀ ability kind amount, facts.ability = .Activated ability →
        ability.effect = .Mana kind amount → ability = ActivatedMana.basic 4#u8 := by
    intro i facts hf
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
      subst facts <;> simp only [registry.Ability.Activated.injEq,reduceCtorEq,false_implies,implies_true]
    all_goals
      intro ability kind amount eq he
      subst ability
      cases he <;> rfl
  exact all ⟨card.val,hc⟩ (Mana.facts card) (Mana.catalog_facts_refines card hc)

theorem generic_bound (card : cards.Card) (hc : card.val < 52) :
    ∀ ability, (Mana.facts card).ability = .Activated ability → ability.cost.mana.generic.val ≤ 6 := by
  have all : ∀ i : Fin 52, ∀ facts : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok facts →
      ∀ ability, facts.ability = .Activated ability → ability.cost.mana.generic.val ≤ 6 := by
    intro i facts hf
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
      subst facts <;> simp only [registry.Ability.Activated.injEq,reduceCtorEq,false_implies,implies_true]
    all_goals
      intro ability eq
      subst ability
      decide
  exact all ⟨card.val,hc⟩ (Mana.facts card) (Mana.catalog_facts_refines card hc)

theorem priority_timing (card : cards.Card) (hc : card.val < 52) :
    ∀ ability, (Mana.facts card).ability = .Activated ability → ability.timing = .Priority := by
  have all : ∀ i : Fin 52, ∀ facts : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok facts →
      ∀ ability, facts.ability = .Activated ability → ability.timing = .Priority := by
    intro i facts hf
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
      subst facts <;> simp only [registry.Ability.Activated.injEq,reduceCtorEq,false_implies,implies_true]
    all_goals
      intro ability eq
      subst ability
      rfl
  exact all ⟨card.val,hc⟩ (Mana.facts card) (Mana.catalog_facts_refines card hc)

#print axioms generic_bound
#print axioms mana_shape
#print axioms valid
#print axioms program_shape
end ActivatedRegistry
