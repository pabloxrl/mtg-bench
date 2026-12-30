import InteractionBlockBoundaryState
import AdvancedFinishInvariant
import InteractionWaitInvariant
import InteractionEndCombat
import TurnFrames

open Aeneas Aeneas.Std mtg_engine
namespace InteractionBlockBoundary

def canonical (g : Game) (pool : interaction.ManaPool) : Game :=
  {g with
    phase := .Block, actor := Foundation.other g.active, priority_point := none,
    priority := ⟨g.active,g.active,false⟩, mana := Array.repeat 2#usize pool}

theorem abstract_canonical (g : Game) (pool : interaction.ManaPool) :
    TwoDeck.abstract (canonical g pool) = InteractionDeclareState.block
      (TwoDeck.abstract {g with mana := Array.repeat 2#usize pool}) := by
  cases active : g.active <;> simp [canonical,TwoDeck.abstract,TwoDeck.player,
    TwoDeck.other,Foundation.other,InteractionDeclareState.block,TwoDeck.phase,active]

theorem preserves {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase = .Block) (point : g.priority_point = some .AfterBlockers)
    (live : g.outcome = none) (empty : g.stack.val = []) (pool : interaction.ManaPool) :
    TurnPreserve.Inv decks (canonical g pool) := by
  refine ⟨⟨?_,h.budget,?_,SpellResourceAllocation.seats_eq _ _ h.resources rfl,h.triggers_empty,h.plain,h.legacy⟩,?_,
    SpellBoardTypes.seats_eq _ _ h.permanents rfl⟩
  · rw [abstract_canonical]
    exact InteractionBlockBoundaryState.valid h.valid (by simp [TwoDeck.abstract,TwoDeck.phase,phase])
      (by simp [TwoDeck.abstract,empty]) (by simp [TwoDeck.abstract,live])
  · rw [abstract_canonical]
    exact InteractionBlockBoundaryState.clock h.clock (by simp [TwoDeck.abstract,TwoDeck.phase,phase])
      (by simp [TwoDeck.abstract,TwoDeck.priorityPoint,point])
  · simpa [TurnState.DrawBudget,TwoDeck.abstract,TwoDeck.priorityPoint,canonical,point] using h.draws

/-- The actual second pass starts damage from the surviving blocker state,
    including responses that left either player as the last priority holder. -/
@[step] theorem accepted {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase = .Block) (point : g.priority_point = some .AfterBlockers)
    (live : g.outcome = none) (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ TurnPreserve.Inv decks r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  obtain ⟨actions,menu,members⟩ := InterfaceClone.returns (InterfaceMenu.total h.toInv)
  apply InteractionPass.advances g actions (TurnPreserve.Inv decks) live menu
    (InteractionWaitInvariant.pass_member g live priority actions.val members)
    (InteractionWaitInvariant.holder h.toInv (by simp [phase]) priority) passed
    (by simp [alloc.vec.Vec.length,empty]) ?_ (fun _ valid => valid.triggers_empty)
  intro pool zero
  have base := preserves h phase point live empty pool
  have checked : Game.advance_priority_window (InteractionCombatAdvance.opened (canonical g pool) .AfterBlockers)
      ⦃ r => TurnPreserve.Inv decks r ⦄ := by
    apply WP.spec_mono (AdvancedFinish.after_blockers base.toInv rfl rfl rfl)
    rintro r ⟨initial,snapshot,frame,transition,clock⟩
    refine ⟨AdvancedFinishInvariant.transition_valid base.toInv rfl rfl rfl live frame transition clock,?_,?_⟩
    · apply TurnFrames.frame_budget h.draws live _ (by simp [point])
      have result_frame := TurnFrames.advance_frame transition
      rw [frame] at result_frame
      exact result_frame
    · apply SpellBoardCombat.advance (g := initial) _ transition
      rw [frame]
      exact SpellBoardTypes.seats_eq _ _ h.permanents rfl
  simpa [canonical,InteractionCombatAdvance.opened,InteractionEndCombat.active h.toInv,phase,point] using checked

end InteractionBlockBoundary
