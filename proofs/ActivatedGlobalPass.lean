import ActivatedGlobalDiscard

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedGlobalPass
open ActivatedGlobal

@[step] theorem accepted (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (hasPriority : InteractionInvariant.HasPriority g)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  cases passed : g.priority.passed with
  | false => exact ActivatedGlobalPriority.waiting decks g h live hasPriority member passed
  | true =>
    by_cases empty : g.stack.val = []
    · cases point : g.priority_point with
      | none =>
        have phase : g.phase = .Main1 ∨ g.phase = .Main2 := by
          simpa [InteractionInvariant.HasPriority,point] using hasPriority
        exact ActivatedGlobalWindows.main decks g h live phase point member passed empty
      | some window =>
        have compatible := h.flow.compatible.window
        cases window with
        | Upkeep =>
          have phase : g.phase = .Main1 := by simpa [InteractionControl.Window,point] using compatible
          exact ActivatedGlobalWindows.upkeep decks g h live phase point member passed empty
        | Draw =>
          exact ActivatedGlobalWindows.simple decks g h live hasPriority member passed empty (Or.inl point)
        | BeginningCombat =>
          exact ActivatedGlobalWindows.simple decks g h live hasPriority member passed empty (Or.inr (Or.inl point))
        | AfterAttackers =>
          have phase : g.phase = .Attack := by simpa [InteractionControl.Window,point] using compatible
          exact ActivatedGlobalWindows.attackers decks g h live phase point member passed empty
        | AfterBlockers =>
          have phase : g.phase = .Block := by simpa [InteractionControl.Window,point] using compatible
          exact ActivatedGlobalDamagePass.blockers decks g h live phase point member passed empty
        | AfterFirstDamage =>
          have phase : g.phase = .Damage ∧ g.first_damage_step = false := by simpa [InteractionControl.Window,point] using compatible
          exact ActivatedGlobalDamagePass.first_damage decks g h live phase.1 point member passed empty
        | AfterDamage =>
          exact ActivatedGlobalWindows.simple decks g h live hasPriority member passed empty (Or.inr (Or.inr (Or.inl point)))
        | EndCombat =>
          exact ActivatedGlobalWindows.simple decks g h live hasPriority member passed empty (Or.inr (Or.inr (Or.inr point)))
        | EndStep =>
          have phase : g.phase = .Main2 := by simpa [InteractionControl.Window,point] using compatible
          exact ActivatedGlobalWindows.end_step decks g h live phase point member passed empty
    · exact ActivatedGlobalPriority.passes decks g h live hasPriority member passed
        (by simpa [alloc.vec.Vec.length] using List.length_pos_iff.mpr empty)

@[step] theorem priority_actions (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (hasPriority : InteractionInvariant.HasPriority g)
    (action : Action) (member : action ∈ SpellLegalMenu.menu g) :
    Game.apply g g.actor action ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  by_cases pass : action = .Pass
  · subst action
    exact accepted decks g h live hasPriority member
  · exact ActivatedGlobal.announces decks g h live hasPriority action member pass

#print axioms accepted
#print axioms priority_actions
end ActivatedGlobalPass
