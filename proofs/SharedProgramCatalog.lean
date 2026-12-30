import SharedSourcePrograms
import SharedFragmentProgram
import SharedStable

open Aeneas Aeneas.Std mtg_engine
namespace SharedProgramCatalog

/-- The selected registry uses single-instruction typed programs. The generic
interpreter still has ordered sequencing, tested separately by compact damage. -/
def Simple (p : spells.Program) : Prop := p.second = none ∧
  ∀ source slot amount, p.first = .Damage source slot (.Fixed amount) → amount.val ≤ 3

theorem catalog (card : cards.Card) (registered : card.val < 60) (p : spells.Program)
    (source : SharedSourcePrograms.Source card p) : Simple p := by
  have all : ∀ i : Fin 60, ∀ facts : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok facts → ∀ p : spells.Program,
      (facts.ability = .Spell p ∨
        (∃ ability : triggers.Ability, facts.ability = .Triggered ability ∧ ability.program = p) ∨
        (∃ ability : activated.Ability, facts.ability = .Activated ability ∧ ability.effect = .Program p)) → Simple p := by
    intro i facts hf p source
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
      subst facts <;> simp at source
    all_goals rcases source with rfl
    all_goals simp [Simple]
  exact all ⟨card.val,registered⟩ (Mana.facts card) (Mana.expanded_facts_refines card registered) p source

theorem damage {decks g held} (spell : StackSpell) (p : spells.Program)
    (core : SharedFragmentCore.Core decks g held (TokenCapacity.program p)
      (CounterCapacity.program p) (SharedTemporaryProgram.charge p))
    (simple : Simple p)
    (marks : ∀ i : Fin 2, ∀ object ∈ g.seats.val[i.val].board.val, object.damage.val ≤ 647) :
    SharedFragmentProgram.DamageReady g p.first := by
  intro source slot amount definition i object member
  have limit := simple.2 source slot amount definition
  have marked := marks i object member
  omega

#print axioms catalog
end SharedProgramCatalog
