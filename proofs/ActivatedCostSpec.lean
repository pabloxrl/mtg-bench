import ActivatedPotentialCosts

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedCostSpec
open InteractionMana

/-- The selected cost is paid before any effect. Supported mana abilities add
    one green mana; program abilities only spend mana and pay their tap symbol. -/
def Paid (ability : activated.Ability) (source : activated.Source)
    (pool payment : interaction.ManaPool) (paid : activated.Paid) : Prop :=
  ActivatedCosts.eligible ability source = true ∧ Payable ability.cost.mana pool payment ∧
  paid.tapped = (source.tapped || ability.cost.tap) ∧
  match ability.effect with
  | .Mana kind amount => kind.val = 4 ∧ amount.val = 1 ∧ payment = ActivatedMana.zeroPool ∧
      amounts paid.pool = (amounts pool).set 4 ((amounts pool)[4]! + 1)
  | .Program _ => genericPaid ability.cost.mana payment 6 = ability.cost.mana.generic.val ∧
      ∀ j, j < 6 → required ability.cost.mana j ≤ (amounts payment)[j]! ∧
        (amounts paid.pool)[j]! + (amounts payment)[j]! = (amounts pool)[j]!

theorem program (ability : activated.Ability) (program : spells.Program)
    (source : activated.Source) (pool payment : interaction.ManaPool) (paid : activated.Paid)
    (valid : activated.Ability.valid ability = .ok true)
    (effect : ability.effect = .Program program)
    (eligible : ActivatedCosts.eligible ability source = true)
    (payable : Payable ability.cost.mana pool payment)
    (prepared : activated.Ability.prepare ability source pool payment = .ok (some paid)) :
    Paid ability source pool payment paid := by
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
    have pure := InteractionMana.pay_refines pool payment ability.cost.mana
    rw [actual,WP.spec_ok] at pure
    rw [same]
    exact ⟨eligible,payable,rfl,by simpa only [effect] using pure⟩

theorem mana (source : activated.Source) (pool : interaction.ManaPool) (paid : activated.Paid)
    (eligible : ActivatedCosts.eligible (ActivatedMana.basic 4#u8) source = true)
    (payable : Payable ActivatedMana.zeroCost pool ActivatedMana.zeroPool)
    (room : (amounts pool)[4]! < 65535)
    (prepared : activated.Ability.prepare (ActivatedMana.basic 4#u8) source pool ActivatedMana.zeroPool = .ok (some paid)) :
    Paid (ActivatedMana.basic 4#u8) source pool ActivatedMana.zeroPool paid := by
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
  exact ⟨eligible,payable,by simp [ActivatedMana.basic],rfl,rfl,rfl,amounts⟩

#print axioms program
#print axioms mana
end ActivatedCostSpec
