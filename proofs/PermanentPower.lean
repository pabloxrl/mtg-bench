import Mana
import CounterCharacteristics

open Aeneas Aeneas.Std mtg_engine
namespace PermanentPower
noncomputable section

/-- Tokens use their own printed power, independently of their origin card. -/
def printed (p : Permanent) : U16 :=
  if p.token.isSome then 1#u16 else (Mana.facts p.card).power

def effective (p : Permanent) : Int :=
  (printed p).val + p.temporary.power.val + p.plus_one_counters.val

/-- Both intermediate additions and the counter cast must fit Rust's I16. -/
structure Bounds (p : Permanent) : Prop where
  base : (printed p).val ≤ 32767
  counters : p.plus_one_counters.val ≤ 32767
  temporary : -32768 ≤ ((printed p).val : Int) + p.temporary.power.val ∧
    ((printed p).val : Int) + p.temporary.power.val ≤ 32767
  total : -32768 ≤ effective p ∧ effective p ≤ 32767

theorem printed_refines (p : Permanent) (hc : p.card.val < 60) :
    Permanent.printed_power p = .ok (printed p) := by
  cases ht : p.token with
  | none => simp [Permanent.printed_power, ht, printed, Mana.expanded_facts_refines p.card hc]
  | some definition => cases definition <;> simp [Permanent.printed_power, ht, printed, tokens.Definition.power]

@[step] theorem power (p : Permanent) (hc : p.card.val < 60) (h : Bounds p) :
    Permanent.power p ⦃ r => r.val = effective p ⦄ := by
  exact CounterCharacteristics.power p {Mana.facts p.card with power := printed p}
    (printed_refines p hc) h.base h.counters h.temporary h.total

@[step] theorem combat (p : Permanent) (hc : p.card.val < 60) (h : Bounds p) :
    Permanent.combat_power p ⦃ r => r.val = (effective p).toNat ⦄ := by
  unfold Permanent.combat_power
  step with power p hc h as ⟨t, he⟩
  split_ifs with positive
  · have cast := IScalar.hcast_inBounds_spec .U16 t (by scalar_tac)
    simp only [lift, WP.spec_ok] at cast
    simp only [WP.spec_ok]
    omega
  · simp only [WP.spec_ok]
    scalar_tac

theorem succeeds (p : Permanent) (hc : p.card.val < 60) (h : Bounds p) :
    ∃ threshold, Permanent.combat_power p = .ok threshold := by
  have checked := combat p hc h
  cases result : Permanent.combat_power p using Result.cases <;> simp_all

/-- The expanded mathematical characteristic table matches the extracted registry. -/
theorem catalog (card : cards.Card) (registered : card.val < 60) :
    (Mana.facts card).power.val = TwoDeck.power card.val := by
  have all : ∀ i : Fin 60, ∀ facts : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok facts →
        facts.power.val = TwoDeck.power i.val := by
    intro i facts hf
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
      subst facts <;> decide +kernel
  exact all ⟨card.val,registered⟩ (Mana.facts card) (Mana.expanded_facts_refines card registered)

theorem abstract (p : Permanent) (registered : p.card.val < 60) :
    (effective p).toNat = TwoDeck.combatPower (TwoDeck.permanent p) := by
  cases token : p.token <;> simp [effective,printed,TwoDeck.combatPower,TwoDeck.permanent,token,catalog p.card registered]

#print axioms combat
#print axioms succeeds
end
end PermanentPower
