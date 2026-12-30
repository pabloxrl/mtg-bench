import InteractionResumeCombat
import InteractionResetState
import TurnFrames

open Aeneas Aeneas.Std mtg_engine
namespace InteractionResumeInvariant

def reset (g : Game) (pool : interaction.ManaPool) : Game :=
  {g with
    actor := g.active, priority := ⟨g.active,g.active,false⟩,
    mana := Array.repeat 2#usize pool}

theorem reset_preserves {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase = .Damage) (point : g.priority_point = some .AfterFirstDamage)
    (live : g.outcome = none) (pool : interaction.ManaPool) : TurnPreserve.Inv decks (reset g pool) := by
  refine ⟨⟨?_,h.budget,h.clock,SpellResourceAllocation.seats_eq _ _ h.resources rfl,h.triggers_empty,h.plain,h.legacy⟩,
    h.draws,SpellBoardTypes.seats_eq _ _ h.permanents rfl⟩
  change TwoDeck.Valid decks (InteractionResetState.reset (TwoDeck.abstract g))
  exact InteractionResetState.valid h.valid (by simp [TwoDeck.abstract,TwoDeck.phase,phase])
    (by simp [TwoDeck.abstract,point]) (by simp [TwoDeck.abstract,live])

/-- The second pass after first-strike responses restores active-player control,
    empties mana and resumes normal damage, irrespective of who passed last. -/
@[step] theorem accepted {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase = .Damage) (point : g.priority_point = some .AfterFirstDamage)
    (normal : g.first_damage_step = false) (live : g.outcome = none)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ TurnPreserve.Inv decks r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  obtain ⟨actions,menu,members⟩ := InterfaceClone.returns (InterfaceMenu.total h.toInv)
  apply InteractionPass.advances g actions (TurnPreserve.Inv decks) live menu
    (InteractionWaitInvariant.pass_member g live priority actions.val members)
    (InteractionWaitInvariant.holder h.toInv (by simp [phase]) priority) passed
    (by simp [alloc.vec.Vec.length,empty]) ?_ (fun _ valid => valid.triggers_empty)
  intro pool zero
  have base := reset_preserves h phase point live pool
  have checked := InteractionResumeCombat.advance base.toInv phase point rfl rfl rfl normal empty live
  have result : Game.advance_damage (InteractionResumeCombat.closed (reset g pool))
      ⦃ r => TurnPreserve.Inv decks r ⦄ := by
    apply WP.spec_mono checked
    intro r hr
    refine ⟨hr.1,?_,SpellBoardCombat.advance
      (g := InteractionResumeCombat.closed (reset g pool))
      (SpellBoardTypes.seats_eq _ _ h.permanents rfl) hr.2⟩
    exact TurnFrames.frame_budget (g := InteractionResumeCombat.closed (reset g pool))
      (by simpa [TurnState.DrawBudget,TwoDeck.abstract,TwoDeck.priorityPoint,
        InteractionResumeCombat.closed,reset,point] using h.draws)
      live (TurnFrames.advance_frame hr.2) (by simp [InteractionResumeCombat.closed])
  simpa [Game.advance_priority_window,point,InteractionResumeCombat.closed,reset,
    InteractionEndCombat.active h.toInv] using result

end InteractionResumeInvariant
