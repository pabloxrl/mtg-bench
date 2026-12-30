import SharedGlobalPriority
import SharedGlobalWindows
import SharedGlobalCleanup
import SharedGlobalDamage

open Aeneas Aeneas.Std mtg_engine
namespace SharedGlobalPass
open SharedGlobal

@[step] theorem accepted (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (hasPriority : InteractionInvariant.HasPriority g)
    (actions : alloc.vec.Vec Action) (actual : Game.legal_actions g = .ok actions) (member : Action.Pass ∈ actions.val) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  cases passed : g.priority.passed with
  | false => exact SharedGlobalPriority.waiting decks g h hasPriority live actions actual member passed
  | true =>
    by_cases empty : g.stack.val = []
    · cases point : g.priority_point with
      | none =>
        have phase : g.phase = .Main1 ∨ g.phase = .Main2 := by
          simpa [InteractionInvariant.HasPriority,point] using hasPriority
        exact SharedGlobalWindows.main decks g h live phase point actions actual member passed empty
      | some window =>
        have compatible := h.flow.compatible.window
        cases window with
        | Upkeep =>
          have phase : g.phase = .Main1 := by simpa [InteractionControl.Window,point] using compatible
          exact SharedGlobalCleanup.upkeep decks g h live phase point actions actual member passed empty
        | Draw =>
          exact SharedGlobalWindows.simple decks g h live actions actual member passed empty (Or.inl point)
        | BeginningCombat =>
          exact SharedGlobalWindows.simple decks g h live actions actual member passed empty (Or.inr (Or.inl point))
        | AfterAttackers =>
          have phase : g.phase = .Attack := by simpa [InteractionControl.Window,point] using compatible
          exact SharedGlobalWindows.attackers decks g h live phase point actions actual member passed empty
        | AfterBlockers =>
          have phase : g.phase = .Block := by simpa [InteractionControl.Window,point] using compatible
          exact SharedGlobalDamage.blockersPassed decks g h live phase point actions actual member passed empty
        | AfterFirstDamage =>
          have phase : g.phase = .Damage ∧ g.first_damage_step = false := by simpa [InteractionControl.Window,point] using compatible
          exact SharedGlobalDamage.firstPassed decks g h live phase.1 point actions actual member passed empty
        | AfterDamage =>
          exact SharedGlobalWindows.simple decks g h live actions actual member passed empty (Or.inr (Or.inr (Or.inl point)))
        | EndCombat =>
          exact SharedGlobalWindows.simple decks g h live actions actual member passed empty (Or.inr (Or.inr (Or.inr point)))
        | EndStep =>
          have phase : g.phase = .Main2 := by simpa [InteractionControl.Window,point] using compatible
          exact SharedGlobalCleanup.endStep decks g h live phase point actions actual member passed empty
    · exact SharedGlobalPriority.passes decks g h hasPriority live actions actual member passed
        (by simpa [alloc.vec.Vec.length] using List.length_pos_iff.mpr empty)


#print axioms accepted
end SharedGlobalPass
