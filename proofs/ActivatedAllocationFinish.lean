import ActivatedAllocationStart

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedAllocationPlan
open CombatReach AdvancedAllocationTargets

/-- Targets are selected at a fresh allocation boundary, including the actual
    surviving normal-step board. Existing partial choices are handled by Fits. -/
def Plan (decks : Fin 2 → cards.Deck) (plan : Game → AdvancedAllocationTargets.Target) : Prop :=
  ∀ g, State decks g → g.phase = .Damage → g.outcome = none →
    Zero g → Fits g (plan g)

theorem block_zero {decks g} (h : State decks g) (hp : g.phase = .Block) (ho : g.outcome = none) : Zero g := by
  intro c hc
  have hz := (h.1 ho).zero (Or.inl (by simp [hp])) (TwoDeck.combat c) (List.mem_map.mpr ⟨c,hc,rfl⟩)
  exact ⟨hz.2,hz.1⟩

def Finished (g : Game) (plan : Game → AdvancedAllocationTargets.Target) (r : Game) : Prop := ∃ initial,
  AdvancedFinish.AfterPools g initial ∧
    (ClosedAfter initial r ∨ NormalResolved initial plan r ∨
      (initial.phase = .Damage ∧ Zero initial ∧ CombatResolved initial (plan initial) plan r))

/-- FinishBlocks, two passes, and at most two matrices with response windows.
    Plans are selected only at the actual allocation states reached. -/
theorem finish_complete {decks g} (h : State decks g)
    (hp : g.phase = .Block) (point : g.priority_point = none)
    (protocol : g.priority = ⟨g.active,g.active,false⟩) (ho : g.outcome = none)
    (plan : Game → AdvancedAllocationTargets.Target) (hplan : Plan decks plan) :
    Bounded Game.apply 411 g (fun r => State decks r ∧ Finished g plan r ∧ r.phase = .Main2) := by
  apply bounded_bind (m := 408) (reach_bounded (start_reach h hp point protocol ho))
  rintro initial ⟨hi,started⟩
  have saved := started
  obtain ⟨pool,prepared,zero,snapshot,frame,transition,clock⟩ := started
  have pphase : prepared.phase = .Damage := by rw [frame]
  have ppoint : prepared.priority_point = none := by rw [frame]; exact point
  have pholder : prepared.priority.holder = prepared.active := by rw [frame]; simp [AdvancedGameDomain.prepare,protocol]
  have pout : prepared.outcome = none := by rw [frame]; exact ho
  have pzero : Zero prepared := by rw [frame]; exact block_zero (g := g) h hp ho
  have pempty : prepared.stack.val = [] := by
    rw [frame]
    exact (h.1 ho).flow.stack (by simp [InteractionInvariant.HasPriority,point,hp])
  cases transition with
  | pending i pending =>
    have fits := hplan initial hi pphase pout pzero
    have hn : NormalPlan decks plan := fun g h hp _ ho hz => hplan g h hp ho hz
    apply bounded_mono (complete_combat hi pphase ppoint pholder pout fits plan hn)
    rintro after ⟨hv,done⟩
    exact ⟨hv,⟨initial,saved,Or.inr (Or.inr ⟨pphase,pzero,done⟩)⟩,combat_phase done⟩
  | terminal result hn effect over =>
    exact bounded_stop ⟨hi,⟨_,saved,Or.inl (Or.inl ⟨rfl,rfl⟩)⟩,rfl⟩
  | normal result pruned hn effect alive normal prunedFrame retained =>
    have phase : (InteractionCombatAdvance.opened pruned .AfterDamage).phase = .Damage := by
      change pruned.phase = .Damage
      rw [prunedFrame]
      exact (AdvancedClock.effect_frames effect).2.1.trans pphase
    have live : (InteractionCombatAdvance.opened pruned .AfterDamage).outcome = none := by
      change pruned.outcome = none
      rw [prunedFrame]
      exact alive
    have empty : (InteractionCombatAdvance.opened pruned .AfterDamage).stack.val = [] := by
      change pruned.stack.val = []
      rw [prunedFrame,AdvancedEffectFacts.frame effect]
      exact pempty
    apply bounded_mono (bounded_add (close_window hi phase rfl live rfl empty) 404)
    rintro after ⟨hv,done⟩
    exact ⟨hv,⟨_,saved,Or.inl done⟩,closed_phase done⟩
  | early result pruned hn effect alive early prunedFrame retained =>
    have phase : (InteractionCombatAdvance.opened pruned .AfterFirstDamage).phase = .Damage := by
      change pruned.phase = .Damage
      rw [prunedFrame]
      exact (AdvancedClock.effect_frames effect).2.1.trans pphase
    have live : (InteractionCombatAdvance.opened pruned .AfterFirstDamage).outcome = none := by
      change pruned.outcome = none
      rw [prunedFrame]
      exact alive
    have empty : (InteractionCombatAdvance.opened pruned .AfterFirstDamage).stack.val = [] := by
      change pruned.stack.val = []
      rw [prunedFrame,AdvancedEffectFacts.frame effect]
      exact pempty
    have normal : (InteractionCombatAdvance.opened pruned .AfterFirstDamage).first_damage_step = false := by
      change pruned.first_damage_step = false
      rw [prunedFrame]
      rfl
    have fresh : Zero (InteractionCombatAdvance.opened pruned .AfterFirstDamage) := by
      change Zero pruned
      exact pruned_zero ⟨prunedFrame,retained⟩
    have hn : NormalPlan decks plan := fun g h hp _ ho hz => hplan g h hp ho hz
    apply bounded_mono (bounded_add (complete_early hi phase rfl rfl rfl normal empty live fresh plan hn) 201)
    rintro after ⟨hv,done⟩
    exact ⟨hv,⟨_,saved,Or.inr (Or.inl done)⟩,normal_phase done⟩

#print axioms finish_complete
end ActivatedAllocationPlan
