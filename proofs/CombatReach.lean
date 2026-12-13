import CombatEntry

open Aeneas Aeneas.Std mtg_engine

namespace CombatReach

/-- A bounded successful history of actual exported Rust transitions. The next
    action is constructed at each state; every production result must succeed. -/
def Reach (transition : Game → Player → Action → Result ((core.result.Result Unit errors.ActionError) × Game)) : Nat → Game → (Game → Prop) → Prop
  | 0, g, post => post g
  | n+1, g, post => ∃ a : Action, transition g g.actor a ⦃ r =>
      r.1 = .Ok () ∧ Reach transition n r.2 post ⦄

theorem mono {transition n g P Q} (h : Reach transition n g P) (himp : ∀ r, P r → Q r) : Reach transition n g Q := by
  induction n generalizing g with
  | zero => exact himp g h
  | succ n ih =>
    obtain ⟨a,ha⟩ := h
    refine ⟨a,WP.spec_mono ha ?_⟩
    rintro ⟨result,r⟩ ⟨hok,hr⟩
    exact ⟨hok,ih hr⟩

theorem reached {transition n g P} (h : Reach transition n g P) : ∃ r, P r := by
  induction n generalizing g with
  | zero => exact ⟨g,h⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨⟨result,r⟩,hok,hr⟩ := WP.spec_exists ha
    exact ih hr

theorem bind {transition n m g P Q} (h : Reach transition n g P) (hnext : ∀ r, P r → Reach transition m r Q) :
    Reach transition (n+m) g Q := by
  induction n generalizing g with
  | zero => simpa using hnext g h
  | succ n ih =>
    obtain ⟨a,ha⟩ := h
    rw [Nat.succ_add]
    refine ⟨a,WP.spec_mono ha ?_⟩
    rintro ⟨result,r⟩ ⟨hok,hr⟩
    exact ⟨hok,ih hr⟩

def Bounded (transition : Game → Player → Action → Result ((core.result.Result Unit errors.ActionError) × Game)) :
    Nat → Game → (Game → Prop) → Prop
  | 0,g,post => post g
  | n+1,g,post => post g ∨ ∃ a : Action, transition g g.actor a ⦃ r =>
      r.1 = .Ok () ∧ Bounded transition n r.2 post ⦄

theorem bounded_stop {transition n g P} (h : P g) : Bounded transition n g P := by
  cases n
  · exact h
  · exact Or.inl h

theorem bounded_mono {transition n g P Q} (h : Bounded transition n g P)
    (himp : ∀ r, P r → Q r) : Bounded transition n g Q := by
  induction n generalizing g with
  | zero => exact himp g h
  | succ n ih =>
    rcases h with h | ⟨a,ha⟩
    · exact Or.inl (himp g h)
    · refine Or.inr ⟨a,WP.spec_mono ha ?_⟩
      rintro ⟨result,r⟩ ⟨hok,hr⟩
      exact ⟨hok,ih hr⟩

theorem bounded_reached {transition n g P} (h : Bounded transition n g P) : ∃ r, P r := by
  induction n generalizing g with
  | zero => exact ⟨g,h⟩
  | succ n ih =>
    rcases h with h | ⟨a,ha⟩
    · exact ⟨g,h⟩
    · obtain ⟨⟨result,r⟩,hok,hr⟩ := WP.spec_exists ha
      exact ih hr

end CombatReach
