import AdvancedAllocationComplete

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

/-- A new normal-step target is supplied only for a valid, surviving, reset
    boundary. Its legality is a choice constraint, not a game-state assumption. -/
def NormalPlan (decks : TwoDeck.Player → cards.Deck) (plan : Game → Target) : Prop :=
  ∀ g, CombatInvariant.Inv decks g → g.phase = .Damage → g.first_damage_step = false →
    g.outcome = none → Zero g → Fits g (plan g)

def CombatResolved (g : Game) (first : Target) (normal : Game → Target) (r : Game) : Prop :=
  (Resolved g first r ∧ r.phase = .Main2) ∨
  (∃ middle, Resolved g first middle ∧ middle.phase = .Damage ∧
    middle.first_damage_step = false ∧ Zero middle ∧
    Resolved middle (normal middle) r ∧ r.phase = .Main2)

/-- At most two matrices are needed. The second is checked against the actual
    surviving participants after state-based actions, never the old blockers. -/
theorem complete_combat {decks g t} (h : CombatInvariant.Inv decks g)
    (hp : g.phase = .Damage) (ho : g.outcome = none) (ht : Fits g t)
    (normal : Game → Target) (hnormal : NormalPlan decks normal) :
    Bounded Game.apply 402 g (fun r => CombatInvariant.Inv decks r ∧ CombatResolved g t normal r) := by
  apply bounded_bind (m := 201) (complete h hp ho ht)
  rintro middle ⟨hv,he⟩
  by_cases hm : middle.phase = .Main2
  · exact bounded_stop ⟨hv,Or.inl ⟨he,hm⟩⟩
  · obtain ⟨_,hfirst,hphase,hout,hzero⟩ := unfinished he hp hm
    have hfits := hnormal middle hv hphase hfirst hout hzero
    apply bounded_mono (complete hv hphase hout hfits)
    rintro after ⟨hafter,heafter⟩
    have hpafter : after.phase = .Main2 := by
      rcases boundary heafter with hh | hh
      · exact hh
      · simp [hfirst] at hh
    exact ⟨hafter,Or.inr ⟨middle,he,hphase,hfirst,hzero,heafter,hpafter⟩⟩

end AdvancedAllocationTargets
