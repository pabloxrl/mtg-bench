import SharedActivatedPayments
import InteractionPaymentOrder
import SpellPayments

open Aeneas Aeneas.Std mtg_engine
namespace SharedActivatedPerSource
open SharedActivatedPayments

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
    (bound : targets.length ≤ 482) : (ActivatedTargets.selectedList choices targets).length ≤ 483 := by
  cases choices <;> simp [ActivatedTargets.selectedList] <;> omega

theorem per_payment_bound (g : Game) (source : Permanent) (ability : activated.Ability)
    (pool : interaction.ManaPool) (targets : List Target) (payment : interaction.ManaPool)
    (bound : targets.length ≤ 482) : (perPayment g source ability pool targets payment).length ≤ 483 := by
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
    (bound : targets.length ≤ 482) :
    (payments.flatMap (perPayment g source ability pool targets)).length ≤ payments.length * 483 := by
  induction payments with
  | nil => simp
  | cons payment rest ih =>
    have hb := per_payment_bound g source ability pool targets payment bound
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem generic_three (card : cards.Card) (hc : card.val < 52) :
    ∀ ability, (Mana.facts card).ability = .Activated ability → ability.cost.mana.generic.val ≤ 3 := by
  have all : ∀ i : Fin 52, ∀ facts : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok facts →
      ∀ ability, facts.ability = .Activated ability → ability.cost.mana.generic.val ≤ 3 := by
    intro i facts hf
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
      subst facts <;> simp only [registry.Ability.Activated.injEq,reduceCtorEq,false_implies,implies_true]
    all_goals
      intro ability eq
      subst ability
      decide
  exact all ⟨card.val,hc⟩ (Mana.facts card) (Mana.catalog_facts_refines card hc)

/-- Actual payment enumeration and both registered effect families compose into
    a deterministic per-source menu, with a conservative bounded allocation. -/
@[step] theorem refines (g : Game) (source : Permanent) (ability : activated.Ability)
    (pool : interaction.ManaPool) (targets : alloc.vec.Vec Target) (actions : alloc.vec.Vec Action)
    (registered : source.card.val < 52)
    (definition : (Mana.facts source.card).ability = .Activated ability)
    (ready : SharedTargets.Ready g) (targetBound : targets.length ≤ 482)
    (capacity : actions.length + 2000000 < Usize.max) :
    sourceMenu g source ability pool targets actions ⦃ r =>
      r.length ≤ actions.length + 2000000 ∧
      r.val = actions.val ++ menu g source ability pool targets.val ⦄ := by
  have small := generic_three source.card registered ability definition
  have generic : ability.cost.mana.generic.val ≤ 6 := by omega
  unfold sourceMenu
  step with WP.spec_and (WP.spec_and (InteractionPaymentExact.payments_exact pool ability.cost.mana generic)
    (InteractionPaymentOrder.payments_exact_order pool ability.cost.mana generic))
    (SpellPayments.payments_total pool ability.cost.mana small)
    as ⟨payments,_,payable,order,hbound,_⟩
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
  · change result.val.length ≤ actions.val.length + 2000000
    rw [hresult,List.length_append]
    have bound := total_bound g source ability pool targets.val payments.val targetBound
    change payments.val.length ≤ 4096 at hbound
    omega
  · simpa only [menu,order] using hresult

#print axioms generic_three
#print axioms refines
end SharedActivatedPerSource
