import InteractionEndCombatSpec

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedAllocationTargets
open CombatReach

theorem bounded_succ {transition n g P} (h : Bounded transition n g P) :
    Bounded transition (n+1) g P := by
  induction n generalizing g with
  | zero => exact Or.inl h
  | succ n ih =>
    rcases h with h | ⟨a,ha⟩
    · exact Or.inl h
    · refine Or.inr ⟨a,WP.spec_mono ha ?_⟩
      rintro ⟨result,r⟩ ⟨hok,hr⟩
      exact ⟨hok,ih hr⟩

theorem bounded_add {transition n g P} (h : Bounded transition n g P) (m : Nat) :
    Bounded transition (n+m) g P := by
  induction m with
  | zero => simpa using h
  | succ m ih => exact bounded_succ ih

theorem bounded_bind {transition n m g P Q} (h : Bounded transition n g P)
    (hnext : ∀ r, P r → Bounded transition m r Q) : Bounded transition (n+m) g Q := by
  induction n generalizing g with
  | zero => simpa using hnext g h
  | succ n ih =>
    rcases h with h | ⟨a,ha⟩
    · simpa only [Nat.add_comm] using bounded_add (hnext g h) (n+1)
    · rw [Nat.succ_add]
      refine Or.inr ⟨a,WP.spec_mono ha ?_⟩
      rintro ⟨result,r⟩ ⟨hok,hr⟩
      exact ⟨hok,ih hr⟩

/-- The selected pass policy closes both post-damage windows, or leaves an
    already terminal combat unchanged. -/
def ClosedAfter (g r : Game) : Prop :=
  (g.phase = .Main2 ∧ r = g) ∨
    ∃ pool, g.priority_point = some .AfterDamage ∧
      InteractionMana.amounts pool = List.replicate 6 0 ∧ r = InteractionEndCombat.finished g pool

theorem closed_phase {g r} (h : ClosedAfter g r) : r.phase = .Main2 := by
  rcases h with ⟨phase,rfl⟩ | ⟨pool,point,zero,rfl⟩
  · exact phase
  · rfl

theorem reach_bounded {transition n g P} (h : Reach transition n g P) : Bounded transition n g P := by
  induction n generalizing g with
  | zero => exact h
  | succ n ih =>
    obtain ⟨a,step⟩ := h
    refine Or.inr ⟨a,WP.spec_mono step ?_⟩
    rintro ⟨result,r⟩ ⟨ok,rest⟩
    exact ⟨ok,ih rest⟩

/-- The second matrix is selected at the actual normal allocation boundary. -/
def NormalResolved (middle : Game) (normal : Game → Target) (r : Game) : Prop :=
  ∃ pool ready, InteractionMana.amounts pool = List.replicate 6 0 ∧
    middle.priority_point = some .AfterFirstDamage ∧
    AdvancedAdvance.Transition (InteractionResumeCombat.closed {middle with mana := Array.repeat 2#usize pool}) ready ∧
    (ClosedAfter ready r ∨
      (ready.phase = .Damage ∧ ready.first_damage_step = false ∧ Zero ready ∧
        ∃ after, Resolved ready (normal ready) after ∧ ClosedAfter after r))

def CombatResolved (g : Game) (first : Target) (normal : Game → Target) (r : Game) : Prop :=
  ∃ middle, Resolved g first middle ∧ (ClosedAfter middle r ∨ NormalResolved middle normal r)

theorem normal_phase {g plan r} (h : NormalResolved g plan r) : r.phase = .Main2 := by
  obtain ⟨pool,ready,_,_,_,done⟩ := h
  rcases done with closed | ⟨_,_,_,after,_,closed⟩ <;> exact closed_phase closed

theorem combat_phase {g first plan r} (h : CombatResolved g first plan r) : r.phase = .Main2 := by
  obtain ⟨middle,_,done⟩ := h
  rcases done with closed | normal
  · exact closed_phase closed
  · exact normal_phase normal

end AdvancedAllocationTargets
