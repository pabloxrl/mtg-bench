import SharedPhaseProgress
import SharedDamageBoundaryRank

open Aeneas Aeneas.Std mtg_engine
namespace SharedPassRank
open SharedGlobal SharedGameRank
noncomputable section

@[step] theorem accepted (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions) (member : Action.Pass ∈ actions.val) :
    Game.apply g g.actor .Pass ⦃ r => r.2.outcome = none → rank r.2 < rank g ⦄ := by
  cases passed : g.priority.passed with
  | false =>
    apply WP.spec_mono (window decks g h live .Pass actions menu member ⟨by simp,Or.inr ⟨priority,fun _ => Or.inl passed⟩⟩)
    exact fun r decreased _ => decreased
  | true =>
    by_cases empty : g.stack.val = []
    · cases point : g.priority_point with
      | none =>
        have phase : g.phase = .Main1 ∨ g.phase = .Main2 := by
          simpa [InteractionInvariant.HasPriority,point] using priority
        exact SharedPhaseProgress.boundary decks g h priority live actions menu member passed empty (Or.inl ⟨point,phase⟩)
      | some atWindow =>
        have compatible := h.flow.compatible.window
        cases atWindow with
        | Upkeep =>
          have phase : g.phase = .Main1 := by simpa [InteractionControl.Window,point] using compatible
          exact SharedPhaseProgress.upkeep decks g h live phase point actions menu member passed empty
        | AfterBlockers =>
          have phase : g.phase = .Block := by simpa [InteractionControl.Window,point] using compatible
          exact SharedDamageBoundaryRank.blockers decks g h live phase point actions menu member passed empty
        | AfterFirstDamage =>
          have phase : g.phase = .Damage ∧ g.first_damage_step = false := by simpa [InteractionControl.Window,point] using compatible
          exact SharedDamageBoundaryRank.first decks g h live phase.1 point actions menu member passed empty
        | EndStep =>
          have phase : g.phase = .Main2 := by simpa [InteractionControl.Window,point] using compatible
          exact SharedPhaseProgress.endStep decks g h live phase point actions menu member passed empty
        | Draw | BeginningCombat | AfterAttackers | AfterDamage | EndCombat =>
          apply SharedPhaseProgress.boundary decks g h priority live actions menu member passed empty
          simp [SharedWindowFrames.Supported,point]
    · apply WP.spec_mono (window decks g h live .Pass actions menu member
        ⟨by simp,Or.inr ⟨priority,fun _ => Or.inr (by simpa [alloc.vec.Vec.length] using List.length_pos_iff.mpr empty)⟩⟩)
      exact fun r decreased _ => decreased

#print axioms accepted
end
end SharedPassRank
