import InteractionControlFrames
import InteractionBlockBoundary
import InteractionResumeInvariant

open Aeneas Aeneas.Std mtg_engine
namespace InteractionControlCombat
open InteractionControl

@[step] theorem blockers {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase = .Block) (point : g.priority_point = some .AfterBlockers)
    (live : g.outcome = none) (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Compatible r.2 ∧
      r.2.phase ≠ .Mulligan ∧ r.2.phase ≠ .Bottom ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  obtain ⟨actions,menu,members⟩ := InterfaceClone.returns (InterfaceMenu.total h.toInv)
  apply InteractionPass.advances_actor_stable g actions (fun r => Compatible r ∧ r.phase ≠ .Mulligan ∧ r.phase ≠ .Bottom)
    live menu (InteractionWaitInvariant.pass_member g live priority actions.val members)
    (InteractionWaitInvariant.holder h.toInv (by simp [phase]) priority) passed
    (by simp [alloc.vec.Vec.length,empty]) ?_
    (fun _ _ valid => ⟨⟨valid.1.window,valid.1.closed⟩,valid.2⟩)
  intro pool zero
  have base := InteractionBlockBoundary.preserves h phase point live empty pool
  have checked : Game.advance_priority_window (InteractionCombatAdvance.opened (InteractionBlockBoundary.canonical g pool) .AfterBlockers)
      ⦃ r => Compatible r ∧ r.phase ≠ .Mulligan ∧ r.phase ≠ .Bottom ⦄ := by
    apply WP.spec_mono (AdvancedFinish.after_blockers base.toInv rfl rfl rfl)
    rintro r ⟨initial,snapshot,frame,transition,clock⟩
    have hp : initial.phase = .Damage := by rw [frame]
    have compatible : Compatible initial := by
      rw [frame]
      constructor
      · simp [Window,AdvancedGameDomain.prepare,InteractionBlockBoundary.canonical]
      · simp [AdvancedGameDomain.prepare,InteractionBlockBoundary.canonical]
    exact ⟨InteractionControlFrames.advance hp compatible transition,
      InteractionControlFrames.advance_closed hp transition⟩
  simpa [InteractionBlockBoundary.canonical,InteractionCombatAdvance.opened,
    InteractionEndCombat.active h.toInv,phase,point] using checked

@[step] theorem resume {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase = .Damage) (point : g.priority_point = some .AfterFirstDamage)
    (normal : g.first_damage_step = false) (live : g.outcome = none)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Compatible r.2 ∧
      r.2.phase ≠ .Mulligan ∧ r.2.phase ≠ .Bottom ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  obtain ⟨actions,menu,members⟩ := InterfaceClone.returns (InterfaceMenu.total h.toInv)
  apply InteractionPass.advances_actor_stable g actions (fun r => Compatible r ∧ r.phase ≠ .Mulligan ∧ r.phase ≠ .Bottom)
    live menu (InteractionWaitInvariant.pass_member g live priority actions.val members)
    (InteractionWaitInvariant.holder h.toInv (by simp [phase]) priority) passed
    (by simp [alloc.vec.Vec.length,empty]) ?_
    (fun _ _ valid => ⟨⟨valid.1.window,valid.1.closed⟩,valid.2⟩)
  intro pool zero
  have base := InteractionResumeInvariant.reset_preserves h phase point live pool
  have checked : Game.advance_damage (InteractionResumeCombat.closed (InteractionResumeInvariant.reset g pool))
      ⦃ r => Compatible r ∧ r.phase ≠ .Mulligan ∧ r.phase ≠ .Bottom ⦄ := by
    apply WP.spec_mono (InteractionResumeCombat.advance base.toInv phase point rfl rfl rfl normal empty live)
    intro r hr
    have compatible : Compatible (InteractionResumeCombat.closed (InteractionResumeInvariant.reset g pool)) := by
      constructor
      · simp [Window,InteractionResumeCombat.closed]
      · simp [InteractionResumeCombat.closed,InteractionResumeInvariant.reset]
    exact ⟨InteractionControlFrames.advance (g := InteractionResumeCombat.closed (InteractionResumeInvariant.reset g pool)) phase compatible hr.2,
      InteractionControlFrames.advance_closed (g := InteractionResumeCombat.closed (InteractionResumeInvariant.reset g pool)) phase hr.2⟩
  simpa [Game.advance_priority_window,point,InteractionResumeCombat.closed,
    InteractionResumeInvariant.reset,InteractionEndCombat.active h.toInv] using checked

end InteractionControlCombat
