import ActivatedCosts

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedMana

def zeroCost : registry.ManaCost :=
  { generic := 0#u16, symbols := Array.repeat 5#usize 0#u16 }
def zeroPool : interaction.ManaPool :=
  { amounts := Array.repeat 6#usize 0#u16 }

def basic (kind : U8) : activated.Ability :=
  { cost := { tap := true, mana := zeroCost }, timing := .Priority,
    effect := .Mana kind 1#u16 }

private theorem add_eval (x y : U32) :
    (x + y : Result U32) = UScalar.tryMk .U32 (x.val + y.val) := rfl

private theorem one32_val : (1#32#uscalar : U32).val = 1 := rfl
private theorem three32_val : (3#32#uscalar : U32).val = 3 := rfl
private theorem four32_val : (4#32#uscalar : U32).val = 4 := rfl

private theorem zero32_val : (0#32#uscalar : U32).val = 0 := rfl

/-- The selected one-mana tap program validates for every mana kind. -/
theorem basic_valid (kind : Fin 6) :
    activated.Ability.valid (basic (U8.ofNat kind.val (by scalar_tac))) = .ok true := by
  fin_cases kind <;> rcases System.Platform.numBits_eq with hbits | hbits <;>
    simp [basic, zeroCost, activated.Ability.valid, activated.Cost.bounded,
      activated.Cost.has_mana_cost, Array.repeat, Array.index_usize,
      UScalar.cast, add_eval, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
      Result.ofOption, hbits, lift, zero32_val]

/-- The legacy basic-land action supplies the unique empty payment for its
    zero mana cost. Paying it preserves every pool coordinate. -/
@[step] theorem pay_zero (pool : interaction.ManaPool) :
    interaction.ManaPool.pay pool zeroCost zeroPool ⦃ result => result = some pool ⦄ := by
  have payable : InteractionMana.Payable zeroCost pool zeroPool := by
    constructor
    · simp [InteractionMana.genericPaid, InteractionMana.required,
        InteractionMana.amounts, zeroCost, zeroPool, Array.repeat, List.range_succ]
    · intro j hj
      have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [InteractionMana.required, InteractionMana.amounts, zeroCost, zeroPool, Array.repeat]
  apply WP.spec_mono (InteractionMana.pay_refines pool zeroPool zeroCost)
  intro result hr
  cases result with
  | none => exact False.elim (hr payable)
  | some next =>
    have same : next.amounts.val = pool.amounts.val := by
      apply List.ext_getElem
      · simp
      · intro j hn hp
        have hj : j < 6 := by simpa using hn
        have coordinate := (hr.2 j hj).2
        have hz : (InteractionMana.amounts zeroPool)[j]! = 0 := by
          have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
          rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [InteractionMana.amounts, zeroPool, Array.repeat]
        rw [hz, Nat.add_zero] at coordinate
        have hnm : j < (next.amounts.val.map UScalar.val).length := by simpa using hn
        have hpm : j < (pool.amounts.val.map UScalar.val).length := by simpa using hp
        simp only [InteractionMana.amounts, getElem!_pos (next.amounts.val.map UScalar.val) j hnm,
          getElem!_pos (pool.amounts.val.map UScalar.val) j hpm, List.getElem_map] at coordinate
        scalar_tac
    have arrays := Aeneas.Std.Array.ext next.amounts pool.amounts same
    cases next
    cases pool
    simp_all

/-- For a noncreature source, the typed one-mana activation is available
    exactly when untapped and the selected pool coordinate has room. -/
@[step] theorem prepare_basic (kind : Fin 6) (source : activated.Source)
    (pool : interaction.ManaPool) (noncreature : source.creature = false) :
    activated.Ability.prepare (basic (U8.ofNat kind.val (by scalar_tac))) source pool zeroPool
      ⦃ result => result.isSome = true ↔ source.tapped = false ∧
          (InteractionMana.amounts pool)[kind.val]! < 65535 ⦄ := by
  unfold activated.Ability.prepare
  rw [basic_valid kind]
  by_cases tapped : source.tapped = true
  · simp [basic, tapped, WP.spec_ok]
  · have untapped : source.tapped = false := by cases h : source.tapped <;> simp_all
    simp only [bind_ok, basic, untapped, noncreature,
      Bool.false_eq_true, ↓reduceIte]
    step with pay_zero pool as ⟨paid, hp⟩
    simp only [hp, bind_ok]
    step with UScalar.cast_inBounds_spec .Usize
      (U8.ofNat kind.val (by scalar_tac)) (by scalar_tac) as ⟨index, hi⟩
    step with InteractionMana.add_one_accepts_iff pool index as ⟨added, ha⟩
    have he : index.val = kind.val := by simpa using hi
    have hb : index.val < 6 := by omega
    cases added <;> simpa [WP.spec_ok, untapped, hb, he] using ha

/-- The immediate effect preserves all other mana coordinates and taps its source. -/
@[step] theorem prepare_basic_paid (kind : Fin 6) (source : activated.Source)
    (pool : interaction.ManaPool) (noncreature : source.creature = false)
    (untapped : source.tapped = false)
    (room : (InteractionMana.amounts pool)[kind.val]! < 65535) :
    activated.Ability.prepare (basic (U8.ofNat kind.val (by scalar_tac))) source pool zeroPool
      ⦃ result => ∃ next, result = some { pool := next, tapped := true } ∧
          InteractionMana.amounts next = (InteractionMana.amounts pool).set
            kind.val ((InteractionMana.amounts pool)[kind.val]! + 1) ⦄ := by
  unfold activated.Ability.prepare
  rw [basic_valid kind]
  simp only [bind_ok, basic, untapped, noncreature, Bool.false_eq_true, ↓reduceIte]
  step with pay_zero pool as ⟨paid, hp⟩
  simp only [hp]
  step with UScalar.cast_inBounds_spec .Usize
    (U8.ofNat kind.val (by scalar_tac)) (by scalar_tac) as ⟨index, hi⟩
  step with InteractionMana.add_refines pool index 1#u16 as ⟨added, ha⟩
  have he : index.val = kind.val := by simpa using hi
  have hb : index.val < 6 := by omega
  have hr : (InteractionMana.amounts pool)[index.val]! + (1#u16).val ≤ 65535 := by
    change _ + 1 ≤ 65535
    rw [he]
    omega
  rw [if_pos ⟨hb, hr⟩] at ha
  obtain ⟨next, rfl, hn⟩ := ha
  simp only [WP.spec_ok]
  exact ⟨next, rfl, by simpa [he] using hn⟩

/-- Every new real definition dispatches through the typed accessor to a valid
    activation. This does not by itself establish reachable-state composition. -/
theorem registry_valid (i : Fin 6) :
    activated.Card.activation (Usize.ofNat (46 + i.val) (by scalar_tac))
      ⦃ result => ∃ ability, result = some ability ∧ activated.Ability.valid ability = .ok true ⦄ := by
  fin_cases i <;>
    simp [activated.Card.activation, cards.Card.facts, cards.CATALOG, Array.index_usize, WP.spec_ok]
  all_goals
    rcases System.Platform.numBits_eq with hbits | hbits <;>
      simp [activated.Ability.valid, activated.Cost.bounded, activated.Cost.has_mana_cost,
        Array.repeat, Array.index_usize, UScalar.cast, add_eval, UScalar.tryMk,
        UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption, lift, zero32_val,
        spells.Program.valid, spells.Program.valid_instruction, spells.Program.filter,
        spells.Program.uses, spells.Instruction.uses, spells.Quantity.value,
        core.option.Option.is_some, hbits, one32_val, three32_val, four32_val, UScalar.ofNatCore_val_eq]

/-- The same real one-mana program respects creature sickness and haste.
    Mana production also requires room in the selected coordinate. -/
@[step] theorem prepare_source (kind : Fin 6) (source : activated.Source)
    (pool : interaction.ManaPool) :
    activated.Ability.prepare (basic (U8.ofNat kind.val (by scalar_tac))) source pool zeroPool
      ⦃ result => result.isSome = true ↔
        ActivatedCosts.eligible (basic (U8.ofNat kind.val (by scalar_tac))) source = true ∧
          (InteractionMana.amounts pool)[kind.val]! < 65535 ⦄ := by
  unfold activated.Ability.prepare
  rw [basic_valid kind]
  cases ht : source.tapped <;> cases hc : source.creature <;>
    cases hs : source.sick <;> cases hh : source.haste <;>
    simp only [bind_ok,basic,ht,hc,hs,hh,Bool.false_eq_true,↓reduceIte,
      ActivatedCosts.eligible,Bool.not_false,Bool.not_true,Bool.false_or,Bool.true_or,
      Bool.false_and,Bool.true_and,WP.spec_ok,Option.isSome_none,false_iff,and_false,false_and]
  all_goals
    step with pay_zero pool as ⟨paid, hp⟩
    simp only [hp,bind_ok]
    step with UScalar.cast_inBounds_spec .Usize
      (U8.ofNat kind.val (by scalar_tac)) (by scalar_tac) as ⟨index, hi⟩
    step with InteractionMana.add_one_accepts_iff pool index as ⟨added, ha⟩
    have he : index.val = kind.val := by simpa using hi
    have hb : index.val < 6 := by omega
    cases added <;> simpa [WP.spec_ok,hb,he] using ha

#print axioms prepare_source
end ActivatedMana
