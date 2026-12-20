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
    (hp : g.phase = .Block) (ho : g.outcome = none) (he : CombatFinish.Started g r) :
    r.phase = .Block ∧ r.priority_point = some .AfterBlockers ∧ r.outcome = none ∧ Zero r := by
  rw [he]
  exact ⟨hp,rfl,ho,block_zero (g := g) h hp⟩

/-- Declaration completion and the two no-response passes are three separate
    API decisions, ending at the first actual damage/allocation boundary. -/
theorem start_reach {decks g} (h : CombatInvariant.Inv decks g)
    (phase : g.phase = .Block) (point : g.priority_point = none)
    (protocol : g.priority = ⟨g.active,g.active,false⟩) (live : g.outcome = none) :
    Reach Game.apply 3 g (fun r => CombatInvariant.Inv decks r ∧ AdvancedFinish.AfterPools g r) := by
  refine ⟨.FinishBlocks,WP.spec_mono (WP.spec_and
    (AdvancedFinishInvariant.finish_blocks_valid h phase point live)
    (CombatAPI.finish_blocks g (CombatInvariant.block_domain h phase point live))) ?_⟩
  rintro ⟨result,r⟩ ⟨⟨ok,opened⟩,_,rfl⟩
  refine ⟨ok,.Pass,WP.spec_mono (InteractionWaitInvariant.passes_state opened
    (by simp [phase]) (by simp [InteractionInvariant.HasPriority]) live rfl) ?_⟩
  rintro ⟨result,r⟩ ⟨ok,waited,rfl⟩
  have hw : CombatInvariant.Inv decks (AdvancedFinish.waiting g) := waited
  obtain ⟨actions,menu,members⟩ := InterfaceClone.returns (InterfaceMenu.total hw)
  refine ⟨ok,.Pass,?_⟩
  exact AdvancedFinishInvariant.after_blockers_pass_valid h phase point protocol live actions menu
    (InteractionWaitInvariant.pass_member (AdvancedFinish.waiting g) live
      (by simp [InteractionInvariant.HasPriority,AdvancedFinish.waiting,InteractionCombatAdvance.opened]) _ members)

def Finished (g : Game) (plan : Game → Target) (r : Game) : Prop := ∃ initial,
  AdvancedFinish.AfterPools g initial ∧
    (ClosedAfter initial r ∨ NormalResolved initial plan r ∨
      (initial.phase = .Damage ∧ Zero initial ∧ CombatResolved initial (plan initial) plan r))

/-- FinishBlocks, two passes, and at most two matrices with response windows.
    Plans are selected only at the actual allocation states reached. -/
theorem finish_complete {decks g} (h : CombatInvariant.Inv decks g)
    (hp : g.phase = .Block) (point : g.priority_point = none)
    (protocol : g.priority = ⟨g.active,g.active,false⟩) (ho : g.outcome = none)
    (plan : Game → Target) (hplan : Plan decks plan) :
    Bounded Game.apply 411 g (fun r => CombatInvariant.Inv decks r ∧ Finished g plan r ∧ r.phase = .Main2) := by
  apply bounded_bind (m := 408) (reach_bounded (start_reach h hp point protocol ho))
  rintro initial ⟨hi,started⟩
  have saved := started
  obtain ⟨pool,prepared,zero,snapshot,frame,transition,clock⟩ := started
  have pphase : prepared.phase = .Damage := by rw [frame]
  have ppoint : prepared.priority_point = none := by rw [frame]; exact point
  have pholder : prepared.priority.holder = prepared.active := by rw [frame]; simp [AdvancedGameDomain.prepare,protocol]
  have pout : prepared.outcome = none := by rw [frame]; exact ho
  have pzero : Zero prepared := by rw [frame]; exact block_zero (g := g) h hp
  have pempty : prepared.stack.val = [] := by
    rw [frame]
    exact AdvancedCombatData.empty_stack (g := g) h (Or.inl hp) point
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

end AdvancedAllocationTargets
