import Mana
import CounterCharacteristics

open Aeneas Aeneas.Std mtg_engine
namespace PermanentToughness
noncomputable section

/-- Tokens use their own printed toughness, independently of their origin card. -/
def printed (p : Permanent) : U16 :=
  if p.token.isSome then 1#u16 else (Mana.facts p.card).toughness

def effective (p : Permanent) : Int :=
  (printed p).val + p.temporary.toughness.val + p.plus_one_counters.val

/-- Both intermediate additions and the counter cast must fit Rust's I16. -/
structure Bounds (p : Permanent) : Prop where
  base : (printed p).val ≤ 32767
  counters : p.plus_one_counters.val ≤ 32767
  temporary : -32768 ≤ ((printed p).val : Int) + p.temporary.toughness.val ∧
    ((printed p).val : Int) + p.temporary.toughness.val ≤ 32767
  total : -32768 ≤ effective p ∧ effective p ≤ 32767

theorem printed_refines (p : Permanent) (hc : p.card.val < 60) :
    Permanent.printed_toughness p = .ok (printed p) := by
  cases ht : p.token with
  | none => simp [Permanent.printed_toughness, ht, printed, Mana.expanded_facts_refines p.card hc]
  | some definition => cases definition <;> simp [Permanent.printed_toughness, ht, printed, tokens.Definition.toughness]

@[step] theorem toughness (p : Permanent) (hc : p.card.val < 60) (h : Bounds p) :
    Permanent.toughness p ⦃ r => r.val = effective p ⦄ := by
  exact CounterCharacteristics.toughness p {Mana.facts p.card with toughness := printed p}
    (printed_refines p hc) h.base h.counters h.temporary h.total

@[step] theorem lethal (p : Permanent) (hc : p.card.val < 60) (h : Bounds p) :
    Permanent.lethal_toughness p ⦃ r => r.val = (effective p).toNat ⦄ := by
  unfold Permanent.lethal_toughness
  step with toughness p hc h as ⟨t, he⟩
  split_ifs with positive
  · have cast := IScalar.hcast_inBounds_spec .U16 t (by scalar_tac)
    simp only [lift, WP.spec_ok] at cast
    simp only [WP.spec_ok]
    omega
  · simp only [WP.spec_ok]
    scalar_tac

theorem succeeds (p : Permanent) (hc : p.card.val < 60) (h : Bounds p) :
    ∃ threshold, Permanent.lethal_toughness p = .ok threshold := by
  have checked := lethal p hc h
  cases result : Permanent.lethal_toughness p using Result.cases <;> simp_all

/-- The expanded mathematical characteristic table matches the extracted registry. -/
theorem catalog (card : cards.Card) (registered : card.val < 60) :
    (Mana.facts card).toughness.val = TwoDeck.toughness card.val := by
  have all : ∀ i : Fin 60, ∀ facts : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok facts →
        facts.toughness.val = TwoDeck.toughness i.val := by
    intro i facts hf
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
      subst facts <;> decide +kernel
  exact all ⟨card.val,registered⟩ (Mana.facts card) (Mana.expanded_facts_refines card registered)

theorem abstract (p : Permanent) (registered : p.card.val < 60) :
    effective p = TwoDeck.effectiveToughness (TwoDeck.permanent p) := by
  cases token : p.token <;> simp [effective,printed,TwoDeck.effectiveToughness,TwoDeck.permanent,token,catalog p.card registered]

#print axioms lethal
#print axioms succeeds
end
end PermanentToughness
