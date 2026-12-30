import SharedReadyWindow
import SharedBoundaryReady
import SharedDamageWindowReady

open Aeneas Aeneas.Std mtg_engine
namespace SharedReadyPass
open SharedGlobal
noncomputable section

@[step] theorem accepted (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions) (member : Action.Pass ∈ actions.val) :
    Game.apply g g.actor .Pass ⦃ r => r.2.outcome = none → SharedDecisionReady.Ready r.2 ⦄ := by
  cases passed : g.priority.passed with
  | false =>
    apply WP.spec_mono (SharedReadyWindow.accepted decks g h live .Pass actions menu member ⟨by simp,Or.inr ⟨priority,fun _ => Or.inl passed⟩⟩)
    exact fun r ready alive => ready alive
  | true =>
    by_cases empty : g.stack.val = []
    · cases point : g.priority_point with
      | none =>
        apply WP.spec_mono (SharedBoundaryReady.passes decks g h priority live actions menu member passed empty
          (by simp [point]) (by simp [point]))
        exact fun r h _ => h.2
      | some atWindow =>
        have compatible := h.flow.compatible.window
        cases atWindow with
        | AfterBlockers =>
          have phase : g.phase = .Block := by simpa [InteractionControl.Window,point] using compatible
          apply WP.spec_mono (SharedDamageWindowReady.blockers (playerDecks decks) g h.state h.combat h.flow
            (h.zero (Or.inr priority)) live phase point actions menu member passed empty)
          exact fun r h _ => h.2
        | AfterFirstDamage =>
          have phase : g.phase = .Damage ∧ g.first_damage_step = false := by simpa [InteractionControl.Window,point] using compatible
          apply WP.spec_mono (SharedDamageWindowReady.afterFirst (playerDecks decks) g h.state h.combat h.flow
            (h.zero (Or.inr priority)) live phase.1 point actions menu member passed empty)
          exact fun r h _ => h.2
        | Upkeep | Draw | BeginningCombat | AfterAttackers | AfterDamage | EndCombat | EndStep =>
          apply WP.spec_mono (SharedBoundaryReady.passes decks g h priority live actions menu member passed empty
            (by simp [point]) (by simp [point]))
          exact fun r h _ => h.2
    · apply WP.spec_mono (SharedReadyWindow.accepted decks g h live .Pass actions menu member
        ⟨by simp,Or.inr ⟨priority,fun _ => Or.inr (by simpa [alloc.vec.Vec.length] using List.length_pos_iff.mpr empty)⟩⟩)
      exact fun r ready alive => ready alive

#print axioms accepted
end
end SharedReadyPass
