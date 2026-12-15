import AdvancedAllocationCombat
import AdvancedFinishInvariant

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedAllocationTargets
open CombatReach

/-- Targets are selected at a fresh allocation boundary, including the actual
    surviving normal-step board. Existing partial choices are handled by Fits. -/
def Plan (decks : TwoDeck.Player → cards.Deck) (plan : Game → Target) : Prop :=
  ∀ g, CombatInvariant.Inv decks g → g.phase = .Damage → g.outcome = none →
    Zero g → Fits g (plan g)

theorem block_zero {decks g} (h : CombatInvariant.Inv decks g) (hp : g.phase = .Block) : Zero g := by
  intro c hc
  have he := CombatState.entries h.valid (TwoDeck.combat c) (List.mem_map.mpr ⟨c,hc,rfl⟩)
  have hz := he.2.2.2.2.2 (by simp [TwoDeck.abstract,TwoDeck.phase,hp])
  change c.assigned_player.val + (c.assigned.val.map UScalar.val).sum = 0 at hz
  change (c.assigned.val.map UScalar.val).sum = 0 ∧ c.assigned_player.val = 0
  omega

theorem started_boundary {decks g r} (h : CombatInvariant.Inv decks g)
    (hp : g.phase = .Block) (ho : g.outcome = none) (he : CombatFinish.Started g r)
    (hr : r.phase ≠ .Main2) : r.phase = .Damage ∧ r.outcome = none ∧ Zero r := by
  obtain ⟨initial,_,hf,ht⟩ := he
  have hphase : initial.phase = .Damage := by rw [hf]
  have hout : initial.outcome = none := by rw [hf]; exact ho
  have hzero : Zero initial := by rw [hf]; exact block_zero (g := g) h hp
  cases ht with
  | pending => exact ⟨hphase,hout,hzero⟩
  | normal => exact False.elim (hr rfl)
  | early_terminal => exact False.elim (hr rfl)
  | early_normal => exact False.elim (hr rfl)
  | early_pending first second i hn hfirst he hout hprune hpending =>
    refine ⟨?_,?_,pruned_zero hprune⟩
    · rw [hprune.1]
      exact (AdvancedClock.effect_frames he).2.1.trans hphase
    · rw [hprune.1]; exact hout

def Finished (g : Game) (plan : Game → Target) (r : Game) : Prop := ∃ initial,
  CombatFinish.Started g initial ∧
  ((initial.phase = .Main2 ∧ r = initial) ∨ CombatResolved initial (plan initial) plan r)

/-- Block completion plus at most two complete allocation matrices. The bound
    includes the FinishBlocks API action; all postconditions use actual effects. -/
theorem finish_complete {decks g} (h : CombatInvariant.Inv decks g)
    (hp : g.phase = .Block) (ho : g.outcome = none)
    (plan : Game → Target) (hplan : Plan decks plan) :
    Bounded Game.apply 403 g (fun r => CombatInvariant.Inv decks r ∧ Finished g plan r ∧ r.phase = .Main2) := by
  refine Or.inr ⟨.FinishBlocks,?_⟩
  apply WP.spec_mono (WP.spec_and (AdvancedFinishInvariant.finish_blocks_valid h hp ho)
    (CombatFinish.finish_blocks h hp ho))
  rintro ⟨result,initial⟩ ⟨⟨hok,hi⟩,_,he⟩
  refine ⟨hok,?_⟩
  by_cases hm : initial.phase = .Main2
  · exact bounded_stop ⟨hi,⟨initial,he,Or.inl ⟨hm,rfl⟩⟩,hm⟩
  · obtain ⟨hphase,hout,hzero⟩ := started_boundary h hp ho he hm
    have ht := hplan initial hi hphase hout hzero
    have hn : NormalPlan decks plan := fun g h hp _ ho hz => hplan g h hp ho hz
    apply bounded_mono (complete_combat hi hphase hout ht plan hn)
    rintro after ⟨hv,hr⟩
    have hpafter : after.phase = .Main2 := by
      rcases hr with ⟨_,hh⟩ | ⟨middle,_,_,_,_,_,hh⟩ <;> exact hh
    exact ⟨hv,⟨initial,he,Or.inr hr⟩,hpafter⟩

end AdvancedAllocationTargets
