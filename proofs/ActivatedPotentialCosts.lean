import ActivatedPotential

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedPotentialCosts
open ActivatedPotential InteractionMana

/-- Every selected non-mana definition consumes an untapped source or mana. -/
theorem program_cost (card : cards.Card) (hc : card.val < 52) :
    ∀ ability program, (Mana.facts card).ability = .Activated ability →
      ability.effect = .Program program → ability.cost.tap = true ∨ 0 < ability.cost.mana.generic.val := by
  have all : ∀ i : Fin 52, ∀ facts : cards.Facts,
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
  exact all ⟨card.val,hc⟩ (Mana.facts card) (Mana.catalog_facts_refines card hc)

/-- Paying a program cost funds its new stack entry, even for repeatable
    mana-only activations whose source is already tapped or summoning-sick. -/
theorem program_credit (ability : activated.Ability) (program : spells.Program)
    (source : activated.Source) (pool payment : interaction.ManaPool) (paid : activated.Paid)
    (valid : activated.Ability.valid ability = .ok true)
    (effect : ability.effect = .Program program)
    (eligible : ActivatedCosts.eligible ability source = true)
    (payable : Payable ability.cost.mana pool payment)
    (cost : ability.cost.tap = true ∨ 0 < ability.cost.mana.generic.val)
    (prepared : activated.Ability.prepare ability source pool payment = .ok (some paid)) :
    credit paid.tapped + total paid.pool + 1 ≤ credit source.tapped + total pool := by
  obtain ⟨result,actual,accepted⟩ := InteractionEffects.exact_result _ _
    (InteractionMana.pay_accepts_iff pool payment ability.cost.mana)
  have some := accepted.mpr payable
  cases result with
  | none => simp at some
  | some remaining =>
    have eligibility : ability.cost.tap = false ∨
        (source.tapped = false ∧ (source.creature = false ∨ source.sick = false ∨ source.haste = true)) := by
      cases tap : ability.cost.tap <;> cases tapped : source.tapped <;>
        cases creature : source.creature <;> cases sick : source.sick <;> cases haste : source.haste <;>
        simp_all [ActivatedCosts.eligible]
    have exact := ActivatedCosts.program_paid ability source pool payment remaining program valid effect actual eligibility
    rw [prepared] at exact
    have same : paid = {pool := remaining,tapped := source.tapped || ability.cost.tap} := by simpa using exact
    rw [same]
    have conserved := payment_total pool payment remaining ability.cost.mana actual
    rcases cost with tap | positive
    · have untapped : source.tapped = false := by
        rcases eligibility with no | yes
        · simp [tap] at no
        · exact yes.1
      simp [credit,tap,untapped]
      omega
    · have spent := payment_positive ability.cost.mana pool payment payable positive
      cases tapped : source.tapped <;> cases tap : ability.cost.tap <;> simp [credit,tapped,tap] <;> omega

theorem mana_credit (source : activated.Source) (pool : interaction.ManaPool) (paid : activated.Paid)
    (eligible : ActivatedCosts.eligible (ActivatedMana.basic 4#u8) source = true)
    (room : (amounts pool)[4]! < 65535)
    (prepared : activated.Ability.prepare (ActivatedMana.basic 4#u8) source pool ActivatedMana.zeroPool = .ok (some paid)) :
    credit paid.tapped + total paid.pool = credit source.tapped + total pool := by
  have untapped : source.tapped = false := by
    cases tapped : source.tapped <;> simp_all [ActivatedCosts.eligible,ActivatedMana.basic]
  have sameSource : activated.Ability.prepare (ActivatedMana.basic 4#u8) source pool ActivatedMana.zeroPool =
      activated.Ability.prepare (ActivatedMana.basic 4#u8) {source with creature := false} pool ActivatedMana.zeroPool := by
    have valid : activated.Ability.valid (ActivatedMana.basic 4#u8) = .ok true := by
      simpa using ActivatedMana.basic_valid (4 : Fin 6)
    simp only [activated.Ability.prepare,valid]
    cases creature : source.creature <;> cases sick : source.sick <;> cases haste : source.haste <;>
      simp_all [ActivatedCosts.eligible,ActivatedMana.basic]
  have result := ActivatedMana.prepare_basic_paid (4 : Fin 6) {source with creature := false} pool rfl untapped room
  change activated.Ability.prepare (ActivatedMana.basic 4#u8) {source with creature := false} pool ActivatedMana.zeroPool
    ⦃ result => ∃ next, result = some {pool := next,tapped := true} ∧
      amounts next = (amounts pool).set 4 ((amounts pool)[4]! + 1) ⦄ at result
  rw [← sameSource,prepared,WP.spec_ok] at result
  obtain ⟨next,same,amounts⟩ := result
  have equal : paid = {pool := next,tapped := true} := by simpa using same
  rw [equal]
  have length : (InteractionMana.amounts pool).length = 6 := by simp [InteractionMana.amounts]
  simp [credit,untapped,total,amounts,length]
  omega

#print axioms mana_credit
#print axioms program_cost
#print axioms program_credit
end ActivatedPotentialCosts
