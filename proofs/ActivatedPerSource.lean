import ActivatedPayments
import InteractionPaymentOrder

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedPerSource
open ActivatedPayments

noncomputable def perPayment (g : Game) (source : Permanent) (ability : activated.Ability)
    (pool : interaction.ManaPool) (targets : List Target) (payment : interaction.ManaPool) : List Action :=
  match ability.effect with
  | .Mana _ _ =>
    if ActivatedCosts.eligible ability (ActivatedSource.snapshot source) &&
        decide ((InteractionMana.amounts pool)[4]! < 65535) then [.Activate source.id payment .None] else []
  | .Program program => programActions g source ability pool (ActivatedTargets.selectedList program.targets targets) payment

noncomputable def menu (g : Game) (source : Permanent) (ability : activated.Ability)
    (pool : interaction.ManaPool) (targets : List Target) : List Action :=
  ((InteractionPaymentOrder.payments (InteractionMana.amounts pool) ability.cost.mana).map
    InteractionPaymentOrder.decode).flatMap (perPayment g source ability pool targets)

def sourceMenu (g : Game) (source : Permanent) (ability : activated.Ability)
    (pool : interaction.ManaPool) (targets : alloc.vec.Vec Target) (actions : alloc.vec.Vec Action) := do
  let payments ← interaction.payments pool ability.cost.mana
  paymentLoop g source ability pool targets payments actions 0#usize

theorem selection_bound (choices : spells.TargetChoices) (targets : List Target)
    (bound : targets.length ≤ 82) : (ActivatedTargets.selectedList choices targets).length ≤ 83 := by
  cases choices <;> simp [ActivatedTargets.selectedList] <;> omega

theorem per_payment_bound (g : Game) (source : Permanent) (ability : activated.Ability)
    (pool : interaction.ManaPool) (targets : List Target) (payment : interaction.ManaPool)
    (bound : targets.length ≤ 82) : (perPayment g source ability pool targets payment).length ≤ 83 := by
  classical
  cases effect : ability.effect with
  | Mana kind amount =>
    simp only [perPayment,effect]
    split <;> simp
  | Program program =>
    simp only [perPayment,effect,programActions]
    split
    · simp only [ActivatedMenu.choices,List.length_map]
      exact le_trans (List.length_filter_le _ _) (selection_bound program.targets targets bound)
    · simp

theorem total_bound (g : Game) (source : Permanent) (ability : activated.Ability)
    (pool : interaction.ManaPool) (targets : List Target) (payments : List interaction.ManaPool)
    (bound : targets.length ≤ 82) :
    (payments.flatMap (perPayment g source ability pool targets)).length ≤ payments.length * 83 := by
  induction payments with
  | nil => simp
  | cons payment rest ih =>
    have hb := per_payment_bound g source ability pool targets payment bound
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Actual payment enumeration and both registered effect families compose into
    a deterministic per-source menu, with a conservative bounded allocation. -/
@[step] theorem refines (g : Game) (source : Permanent) (ability : activated.Ability)
    (pool : interaction.ManaPool) (targets : alloc.vec.Vec Target) (actions : alloc.vec.Vec Action)
    (registered : source.card.val < 52)
    (definition : (Mana.facts source.card).ability = .Activated ability)
    (ready : SpellTargets.Ready g) (targetBound : targets.length ≤ 82)
    (capacity : actions.length + 10000000 < Usize.max) :
    sourceMenu g source ability pool targets actions ⦃ r =>
      r.length ≤ actions.length + 10000000 ∧
      r.val = actions.val ++ menu g source ability pool targets.val ⦄ := by
  have generic := ActivatedRegistry.generic_bound source.card registered ability definition
  unfold sourceMenu
  step with WP.spec_and (InteractionPaymentExact.payments_exact pool ability.cost.mana generic)
    (InteractionPaymentOrder.payments_exact_order pool ability.cost.mana generic)
    as ⟨payments,hbound,payable,order⟩
  have executes : paymentLoop g source ability pool targets payments actions 0#usize ⦃ r =>
      r.val = actions.val ++ payments.val.flatMap (perPayment g source ability pool targets.val) ⦄ := by
    cases effect : ability.effect with
    | Mana kind amount =>
      apply WP.spec_mono (catalog_mana_payments g source ability pool targets payments actions registered kind amount
        definition effect (fun p hp => (payable p).mp hp) ready (by scalar_tac))
      intro r hr
      have expand : perPayment g source ability pool targets.val = (fun payment => perPayment g source ability pool targets.val payment) := rfl
      rw [expand]
      simpa only [perPayment,effect] using hr
    | Program program =>
      have count := selection_bound program.targets targets.val targetBound
      have product := Nat.mul_le_mul hbound count
      apply WP.spec_mono (catalog_program_payments g source ability pool targets payments actions registered program
        definition effect ready (by scalar_tac) (by scalar_tac))
      intro r hr
      have expand : perPayment g source ability pool targets.val = (fun payment => perPayment g source ability pool targets.val payment) := rfl
      rw [expand]
      simpa only [perPayment,effect] using hr
  step with executes as ⟨result,hresult⟩
  constructor
  · change result.val.length ≤ actions.val.length + 10000000
    rw [hresult,List.length_append]
    have bound := total_bound g source ability pool targets.val payments.val targetBound
    change payments.val.length ≤ 117649 at hbound
    omega
  · simpa only [menu,order] using hresult

#print axioms refines
end ActivatedPerSource
