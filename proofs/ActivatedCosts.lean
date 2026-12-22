import InteractionMana

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedCosts

/-- Exact equality for the closed timing restriction enum. -/
theorem timing_eq (a b : activated.Timing) :
    ∃ result, activated.Timing.Insts.CoreCmpPartialEqTiming.eq a b = .ok result ∧
      (result = true ↔ a = b) := by
  cases a <;> cases b <;>
    simp [activated.Timing.Insts.CoreCmpPartialEqTiming.eq,activated.Timing.read_discriminant]

/-- Component rejection fact; registry validity is a separate obligation. -/
theorem invalid_rejected (a : activated.Ability) (s : activated.Source)
    (pool payment : interaction.ManaPool)
    (h : activated.Ability.valid a = .ok false) :
    activated.Ability.prepare a s pool payment = .ok none := by
  simp [activated.Ability.prepare, h]

/-- A tapped source cannot pay a tap-symbol cost. -/
theorem tapped_rejected (a : activated.Ability) (s : activated.Source)
    (pool payment : interaction.ManaPool)
    (hv : activated.Ability.valid a = .ok true)
    (ht : a.cost.tap = true) (hs : s.tapped = true) :
    activated.Ability.prepare a s pool payment = .ok none := by
  simp [activated.Ability.prepare, hv, ht, hs]

/-- Sickness restricts creature tap-symbol costs without haste. -/
theorem sick_rejected (a : activated.Ability) (s : activated.Source)
    (pool payment : interaction.ManaPool)
    (hv : activated.Ability.valid a = .ok true)
    (ht : a.cost.tap = true) (hu : s.tapped = false)
    (hc : s.creature = true) (hs : s.sick = true) (hh : s.haste = false) :
    activated.Ability.prepare a s pool payment = .ok none := by
  simp [activated.Ability.prepare, hv, ht, hu, hc, hs, hh]

/-- An unaffordable cost cannot be financed by the activation's effect. -/
theorem unpaid_rejected (a : activated.Ability) (s : activated.Source)
    (pool payment : interaction.ManaPool)
    (hv : activated.Ability.valid a = .ok true)
    (hp : interaction.ManaPool.pay pool a.cost.mana payment = .ok none) :
    activated.Ability.prepare a s pool payment = .ok none := by
  cases ht : a.cost.tap <;> cases hu : s.tapped <;>
    cases hc : s.creature <;> cases hs : s.sick <;> cases hh : s.haste <;>
    simp [activated.Ability.prepare, hv, ht, hu, hc, hs, hh, hp]

/-- A legal non-mana activation spends the announced payment and records only
    its tap cost. Its shared effect remains deferred to stack resolution. -/
theorem program_paid (a : activated.Ability) (s : activated.Source)
    (pool payment remaining : interaction.ManaPool) (program : spells.Program)
    (hv : activated.Ability.valid a = .ok true)
    (he : a.effect = .Program program)
    (hp : interaction.ManaPool.pay pool a.cost.mana payment = .ok (some remaining))
    (eligible : a.cost.tap = false ∨
      (s.tapped = false ∧ (s.creature = false ∨ s.sick = false ∨ s.haste = true))) :
    activated.Ability.prepare a s pool payment =
      .ok (some { pool := remaining, tapped := s.tapped || a.cost.tap }) := by
  cases ht : a.cost.tap <;> cases hu : s.tapped <;>
    cases hc : s.creature <;> cases hs : s.sick <;> cases hh : s.haste <;>
    simp_all [activated.Ability.prepare]

/-- Mana production uses the pool after payment, and is committed together with
    the tap cost. Cast and addition premises expose the resource/overflow checks. -/
theorem mana_paid (a : activated.Ability) (s : activated.Source)
    (pool payment remaining produced : interaction.ManaPool)
    (kind : U8) (index : Usize) (amount : U16)
    (hv : activated.Ability.valid a = .ok true)
    (he : a.effect = .Mana kind amount)
    (hp : interaction.ManaPool.pay pool a.cost.mana payment = .ok (some remaining))
    (hcast : lift (UScalar.cast .Usize kind) = (.ok index : Result Usize))
    (ha : interaction.ManaPool.add remaining index amount = .ok (some produced))
    (eligible : a.cost.tap = false ∨
      (s.tapped = false ∧ (s.creature = false ∨ s.sick = false ∨ s.haste = true))) :
    activated.Ability.prepare a s pool payment =
      .ok (some { pool := produced, tapped := s.tapped || a.cost.tap }) := by
  cases ht : a.cost.tap <;> cases hu : s.tapped <;>
    cases hc : s.creature <;> cases hs : s.sick <;> cases hh : s.haste <;>
    simp_all [activated.Ability.prepare]

/-- Tap-symbol restrictions are independent of whether the mana cost is affordable. -/
def eligible (a : activated.Ability) (s : activated.Source) : Bool :=
  !a.cost.tap || (!s.tapped && (!s.creature || !s.sick || s.haste))

private theorem returns {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ r => P r ⦄) : ∃ r, m = .ok r ∧ P r := by
  cases m using Result.cases <;> simp_all

/-- Exact availability for non-mana activations, derived from the checked
    payment interpreter rather than assuming a successful preparation. -/
theorem program_available (a : activated.Ability) (s : activated.Source)
    (pool payment : interaction.ManaPool) (program : spells.Program)
    (valid : activated.Ability.valid a = .ok true)
    (effect : a.effect = .Program program) :
    activated.Ability.prepare a s pool payment ⦃ r =>
      r.isSome = true ↔ eligible a s = true ∧ InteractionMana.Payable a.cost.mana pool payment ⦄ := by
  obtain ⟨remaining,hpay,haccept⟩ := returns (InteractionMana.pay_accepts_iff pool payment a.cost.mana)
  cases remaining <;> cases ht : a.cost.tap <;> cases hu : s.tapped <;>
    cases hc : s.creature <;> cases hs : s.sick <;> cases hh : s.haste <;>
    simp_all [activated.Ability.prepare,eligible,WP.spec_ok]

#print axioms program_available
end ActivatedCosts
