import SharedActionEffect

open Aeneas Aeneas.Std mtg_engine
namespace SharedActionPass
open SharedGlobal SharedActionEffect

@[step] theorem accepted (decks : Fin 2 → cards.Deck) (g : Game)
    (before : Live decks g) (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions) (member : Action.Pass ∈ actions.val) :
    Game.apply g g.actor .Pass ⦃ r => Effect g .Pass r.2 ⦄ := by
  cases passed : g.priority.passed with
  | false =>
    exact window decks g before live .Pass actions menu member ⟨by simp,Or.inr ⟨priority,fun _ => Or.inl passed⟩⟩
  | true =>
    by_cases empty : g.stack.val = []
    · have boundary : Game.apply g g.actor .Pass ⦃ r => SharedBoundarySpec.Effect g r.2 ⦄ := by
        cases point : g.priority_point with
        | none =>
          apply WP.spec_mono (SharedBoundarySpec.ordinary decks g before priority live actions menu member passed empty
            (by simp [point]) (by simp [point]))
          exact fun r h => h.2
        | some atWindow =>
          have compatible := before.flow.compatible.window
          cases atWindow with
          | AfterBlockers =>
            have phase : g.phase = .Block := by simpa [InteractionControl.Window,point] using compatible
            apply WP.spec_mono (SharedBoundarySpec.blockers (playerDecks decks) g before.state before.combat before.flow
              (before.zero (Or.inr priority)) live phase point actions menu member passed empty)
            exact fun r h => h.2
          | AfterFirstDamage =>
            have phase : g.phase = .Damage ∧ g.first_damage_step = false := by simpa [InteractionControl.Window,point] using compatible
            apply WP.spec_mono (SharedBoundarySpec.afterFirst (playerDecks decks) g before.state before.combat before.flow
              (before.zero (Or.inr priority)) live phase.1 point actions menu member passed empty)
            exact fun r h => h.2
          | Upkeep | Draw | BeginningCombat | AfterAttackers | AfterDamage | EndCombat | EndStep =>
            apply WP.spec_mono (SharedBoundarySpec.ordinary decks g before priority live actions menu member passed empty
              (by simp [point]) (by simp [point]))
            exact fun r h => h.2
      apply WP.spec_mono boundary
      exact fun r h => by simpa [Effect,passed,empty] using h
    · exact window decks g before live .Pass actions menu member
        ⟨by simp,Or.inr ⟨priority,fun _ => Or.inr (by simpa [alloc.vec.Vec.length] using List.length_pos_iff.mpr empty)⟩⟩

#print axioms accepted
end SharedActionPass
