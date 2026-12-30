import SharedActivationSpec
import SharedTapProgress

open Aeneas Aeneas.Std mtg_engine
namespace SharedActivationCostProgress
open ActivatedPotential InteractionMana

/-- The selected repeatable untapped-free program costs four mana; all other
program announcements consume an untapped source. -/
theorem program_cost (card : cards.Card) (hc : card.val < 52) :
    ∀ ability program, (Mana.facts card).ability = .Activated ability →
      ability.effect = .Program program → ability.cost.tap = true ∨
        (ability.cost.mana.generic.val = 3 ∧ required ability.cost.mana 1 = 1) := by
  have all : ∀ i : Fin 52, ∀ facts : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok facts →
      ∀ ability program, facts.ability = .Activated ability →
        ability.effect = .Program program → ability.cost.tap = true ∨
          (ability.cost.mana.generic.val = 3 ∧ required ability.cost.mana 1 = 1) := by
    intro i facts hf
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
      subst facts <;> simp only [registry.Ability.Activated.injEq,reduceCtorEq,false_implies,implies_true]
    all_goals
      intro ability program eq effect
      subst ability
      cases effect <;> simp [required]
  exact all ⟨card.val,hc⟩ (Mana.facts card) (Mana.catalog_facts_refines card hc)

theorem program_spent (card : cards.Card) (hc : card.val < 52)
    (ability : activated.Ability) (program : spells.Program)
    (source : activated.Source) (pool payment : interaction.ManaPool) (paid : activated.Paid)
    (definition : (Mana.facts card).ability = .Activated ability)
    (effect : ability.effect = .Program program)
    (cost : ActivatedCostSpec.Paid ability source pool payment paid) :
    12 * credit paid.tapped + 3 * total paid.pool + 12 ≤
      12 * credit source.tapped + 3 * total pool := by
  obtain ⟨eligible,payable,tapped,details⟩ := cost
  rw [effect] at details
  have h0 := (details.2 0 (by decide)).2
  have h1 := (details.2 1 (by decide)).2
  have h2 := (details.2 2 (by decide)).2
  have h3 := (details.2 3 (by decide)).2
  have h4 := (details.2 4 (by decide)).2
  have h5 := (details.2 5 (by decide)).2
  have conservation : total paid.pool + total payment = total pool := by unfold total; omega
  rcases program_cost card hc ability program definition effect with tap | ⟨generic,blue⟩
  · have untapped : source.tapped = false := by
      cases h : source.tapped <;> simp_all [ActivatedCosts.eligible]
    simp only [tapped,untapped,tap,credit,Bool.false_or,Bool.false_eq_true,↓reduceIte]
    omega
  · have bluePaid := (details.2 1 (by decide)).1
    have genericPaid := details.1
    simp only [InteractionMana.genericPaid,List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil,
      List.sum_append,List.sum_cons,List.sum_nil] at genericPaid
    have spent : 4 ≤ total payment := by unfold total; omega
    cases s : source.tapped <;> cases t : ability.cost.tap <;> simp [tapped,credit,s,t] <;> omega

#print axioms program_cost
#print axioms program_spent
end SharedActivationCostProgress
