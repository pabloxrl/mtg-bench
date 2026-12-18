import generated.MtgEngine

open Aeneas Aeneas.Std mtg_engine

namespace InteractionMana

def amounts (pool : interaction.ManaPool) : List Nat :=
  pool.amounts.val.map UScalar.val

@[step] theorem empty_refines : interaction.ManaPool.empty ⦃ r =>
    amounts r = List.replicate 6 0 ⦄ := by
  simp [interaction.ManaPool.empty, amounts, Array.repeat]

/-- Pool growth either rejects without an updated pool, or changes exactly the
chosen mana kind. Overflow is rejected rather than saturated or wrapped. -/
@[step] theorem add_refines (pool : interaction.ManaPool) (kind : Usize) (n : U16) :
    interaction.ManaPool.add pool kind n ⦃ r =>
      if kind.val < 6 ∧ (amounts pool)[kind.val]! + n.val ≤ 65535 then
        ∃ next, r = some next ∧
          amounts next = (amounts pool).set kind.val ((amounts pool)[kind.val]! + n.val)
      else r = none ⦄ := by
  unfold interaction.ManaPool.add
  split
  · simp only [WP.spec_ok]
    have h : ¬ kind.val < 6 := by scalar_tac
    simp [h]
  · have hk : kind.val < 6 := by scalar_tac
    have hlen : kind.val < pool.amounts.val.length := by simpa using hk
    step as ⟨current, hc⟩
    have hv : current.val = (amounts pool)[kind.val]! := by
      simp [amounts, hc, List.getElem?_eq_getElem hlen]
    step as ⟨space, hs⟩
    · change current.val ≤ 65535
      scalar_tac
    change space.val = 65535 - current.val at hs
    split
    · simp only [WP.spec_ok]
      have h : ¬ (amounts pool)[kind.val]! + n.val ≤ 65535 := by scalar_tac
      simp only [hk, h, and_false, ↓reduceIte]
    · step as ⟨total, ht⟩
      step as ⟨updated, hu⟩
      have h : (amounts pool)[kind.val]! + n.val ≤ 65535 := by scalar_tac
      simp only [hk, h, and_self, ↓reduceIte]
      simp [amounts, hu, List.map_set, ht, hv]

/-- The arithmetic bound accounts for six independent u16 quantities, including
colorless. There is no assumption that a payment or cost is affordable. -/
theorem pay_total (pool payment : interaction.ManaPool) (cost : registry.ManaCost) :
    interaction.ManaPool.pay pool cost payment ⦃ _ => True ⦄ := by
  unfold interaction.ManaPool.pay interaction.ManaPool.pay_loop
  apply loop.spec_decr_nat
    (fun x => 6 - x.2.2.2.val)
    (fun x => x.2.2.2.val ≤ 6 ∧ x.2.2.1.val ≤ x.2.2.2.val * 65535)
  · rintro ⟨cost, remaining, total, i⟩ ⟨hi, ht⟩
    dsimp only at hi ht
    unfold interaction.ManaPool.pay_loop.body
    by_cases h : i < 6#usize
    · simp only [h, ↓reduceIte]
      have hr : (if i < 5#usize then do
            let required ← Array.index_usize cost.symbols i
            Result.ok (cost, required)
          else Result.ok (cost, 0#u16)) ⦃ r => r.1 = cost ⦄ := by
        split
        · step
        · simp
      apply WP.spec_bind hr
      rintro ⟨cost', required⟩ hc
      dsimp only at hc
      subst cost'
      step
      step
      split_ifs
      · simp
      · simp
      · step
        step
        step
        step
        step
        step
        constructor <;> scalar_tac
    · simp only [h, ↓reduceIte]
      step
      split <;> simp
  · simp

def required (cost : registry.ManaCost) (i : Nat) : Nat :=
  if i < 5 then (cost.symbols.val[i]!).val else 0

def genericPaid (cost : registry.ManaCost) (payment : interaction.ManaPool) (n : Nat) : Nat :=
  ((List.range n).map fun i => (amounts payment)[i]! - required cost i).sum

@[simp] theorem genericPaid_succ (cost : registry.ManaCost)
    (payment : interaction.ManaPool) (n : Nat) :
    genericPaid cost payment (n + 1) = genericPaid cost payment n +
      ((amounts payment)[n]! - required cost n) := by
  simp [genericPaid, List.range_succ]

def Payable (cost : registry.ManaCost) (pool payment : interaction.ManaPool) : Prop :=
  genericPaid cost payment 6 = cost.generic.val ∧
  ∀ j, j < 6 → required cost j ≤ (amounts payment)[j]! ∧
    (amounts payment)[j]! ≤ (amounts pool)[j]!

/-- Every successful payment supplies each colored symbol, spends only available
mana, preserves all unspent mana, and pays exactly the announced generic cost.
Every rejected payment violates at least one of these legality conditions. -/
theorem pay_refines (pool payment : interaction.ManaPool) (cost : registry.ManaCost) :
    interaction.ManaPool.pay pool cost payment ⦃ r =>
      match r with
      | none => ¬ Payable cost pool payment
      | some next => genericPaid cost payment 6 = cost.generic.val ∧
        ∀ j, j < 6 → required cost j ≤ (amounts payment)[j]! ∧
          (amounts next)[j]! + (amounts payment)[j]! = (amounts pool)[j]! ⦄ := by
  unfold interaction.ManaPool.pay interaction.ManaPool.pay_loop
  apply loop.spec_decr_nat
    (fun x => 6 - x.2.2.2.val)
    (fun x => x.1 = cost ∧ x.2.2.2.val ≤ 6 ∧
      x.2.2.1.val ≤ x.2.2.2.val * 65535 ∧
      x.2.2.1.val = genericPaid cost payment x.2.2.2.val ∧
      ∀ j, j < x.2.2.2.val → required cost j ≤ (amounts payment)[j]! ∧
        (amounts x.2.1)[j]! + (amounts payment)[j]! = (amounts pool)[j]!)
  · rintro ⟨cost', remaining, total, i⟩ ⟨hcost, hi, ht, hsum, hprefix⟩
    dsimp only at hcost
    subst cost'
    dsimp only at hi ht hsum hprefix
    unfold interaction.ManaPool.pay_loop.body
    by_cases h : i < 6#usize
    · simp only [h, ↓reduceIte]
      have hr : (if i < 5#usize then do
            let needed ← Array.index_usize cost.symbols i
            Result.ok (cost, needed)
          else Result.ok (cost, 0#u16)) ⦃ r =>
            r.1 = cost ∧ r.2.val = required cost i.val ⦄ := by
        split
        · step as ⟨needed, hn⟩
          simp [required, hn, getElem!_pos, show i.val < 5 by scalar_tac]
        · simp [required, show ¬ i.val < 5 by scalar_tac]
      apply WP.spec_bind hr
      rintro ⟨cost', needed⟩ ⟨hc, hn⟩
      dsimp only at hc hn
      subst cost'
      step as ⟨paid, hp⟩
      step as ⟨available, ha⟩
      have hlp : i.val < payment.amounts.val.length := by scalar_tac
      have hla : i.val < pool.amounts.val.length := by scalar_tac
      have hpv : paid.val = (amounts payment)[i.val]! := by
        simp [amounts, hp, List.getElem?_eq_getElem hlp]
      have hav : available.val = (amounts pool)[i.val]! := by
        simp [amounts, ha, List.getElem?_eq_getElem hla]
      split_ifs
      · simp only [WP.spec_ok]
        intro valid
        have hv := valid.2 i.val (by scalar_tac)
        scalar_tac
      · simp only [WP.spec_ok]
        intro valid
        have hv := valid.2 i.val (by scalar_tac)
        scalar_tac
      · step as ⟨left, hl⟩
        step as ⟨updated, hu⟩
        step as ⟨extra, he⟩
        step as ⟨wide, hw⟩
        step as ⟨total', ht'⟩
        step as ⟨i', hi'⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · scalar_tac
        · scalar_tac
        · rw [hi', genericPaid_succ]
          scalar_tac
        · intro j hj
          have hj6 : j < 6 := by scalar_tac
          have hlen : j < remaining.amounts.val.length := by simpa using hj6
          have hget : (amounts { amounts := updated })[j]! =
              if i.val = j then left.val else (amounts remaining)[j]! := by
            simp only [amounts, hu, Array.set_val_eq, List.map_set]
            rw [getElem!_pos _ j (by simpa using hlen),
              getElem!_pos _ j (by simpa using hlen)]
            simp only [List.getElem_set]
          rw [hget]
          by_cases heq : i.val = j
          · subst j
            simp only [↓reduceIte]
            constructor <;> scalar_tac
          · simp only [heq, ↓reduceIte]
            exact hprefix j (by scalar_tac)
        · scalar_tac
    · simp only [h, ↓reduceIte]
      have hi6 : i.val = 6 := by scalar_tac
      step as ⟨costwide, hc⟩
      split
      · simp only [WP.spec_ok]
        constructor
        · scalar_tac
        · simpa [hi6] using hprefix
      · simp only [WP.spec_ok]
        intro valid
        have hv := valid.1
        scalar_tac
  · simp [genericPaid]

/-- Legality is necessary and sufficient; a legal choice is never silently
discarded merely because another choice spends different mana. -/
theorem pay_accepts_iff (pool payment : interaction.ManaPool) (cost : registry.ManaCost) :
    interaction.ManaPool.pay pool cost payment ⦃ r =>
      r.isSome = true ↔ Payable cost pool payment ⦄ := by
  apply WP.spec_mono (pay_refines pool payment cost)
  intro r hr
  cases r with
  | none => simpa using hr
  | some next =>
    constructor
    · intro _
      refine ⟨hr.1, ?_⟩
      intro j hj
      have h := hr.2 j hj
      exact ⟨h.1, by omega⟩
    · intro _
      rfl

/-- A one-mana activation is available exactly when its kind exists and its
counter has room. This is the overflow test used by the runtime action menu. -/
theorem add_one_accepts_iff (pool : interaction.ManaPool) (kind : Usize) :
    interaction.ManaPool.add pool kind 1#u16 ⦃ r =>
      r.isSome = true ↔ kind.val < 6 ∧ (amounts pool)[kind.val]! < 65535 ⦄ := by
  apply WP.spec_mono (add_refines pool kind 1#u16)
  intro r hr
  by_cases h : kind.val < 6 ∧ (amounts pool)[kind.val]! + 1 ≤ 65535
  · simp only [show (1#u16).val = 1 from rfl, h, ↓reduceIte] at hr
    obtain ⟨next, rfl, _⟩ := hr
    simp only [Option.isSome_some, true_iff]
    omega
  · simp only [show (1#u16).val = 1 from rfl, h, ↓reduceIte] at hr
    subst r
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
    omega

end InteractionMana
