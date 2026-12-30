import SharedSafeState
import SharedGlobalPriority

open Aeneas Aeneas.Std mtg_engine
namespace SharedSafePriority
open SharedGlobal

@[step] theorem passes (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions) (member : Action.Pass ∈ actions.val)
    (passed : g.priority.passed = true) (nonempty : 0 < g.stack.length) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ SharedSafeState.Valid (playerDecks decks) r.2 ⦄ := by
  have empty := TriggerMenu.ordinary_empty g actions .Pass live menu member (by simp [TriggerMenu.PlacementChoice])
  have holder := before.state.protocol.ordinary (SharedProtocol.empty g.triggers empty) priority
  have geometry := SharedGlobal.geometry decks g before
  have life : Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedLifeFrames.Retained g r.2 ⦄ := by
    apply InteractionPass.resolves_actor_stable g actions (ActivatedLifeFrames.Retained g) live menu member holder passed nonempty
    · intro rest spell top
      exact SharedLifeResolution.resolves (playerDecks decks) g rest spell top.symm before.state.toObjects
        before.state.stable before.state.lands geometry.combat geometry.blockers
    · exact fun _ _ h => ⟨h.shape,h.life⟩
  apply WP.spec_mono (WP.spec_and life
    (SharedTurnResolution.resolves (playerDecks decks) g actions before.state priority live menu member passed nonempty geometry.combat geometry.blockers))
  rintro r ⟨frame,core⟩
  exact ⟨core.1,SharedSafeState.frame _ g r.2 (SharedSafeState.live decks g before live) core.2.1 frame.2⟩

@[step] theorem waiting (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions) (member : Action.Pass ∈ actions.val)
    (passed : g.priority.passed = false) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ SharedSafeState.Valid (playerDecks decks) r.2 ⦄ := by
  have empty := TriggerMenu.ordinary_empty g actions .Pass live menu member (by simp [TriggerMenu.PlacementChoice])
  have holder := before.state.protocol.ordinary (SharedProtocol.empty g.triggers empty) priority
  have core := SharedTurnCore.waiting (playerDecks decks) g actions before.state priority live menu member passed
  rw [InteractionPass.waiting g actions live menu member holder passed,WP.spec_ok] at core ⊢
  exact ⟨core.1,SharedSafeState.frame _ g _ (SharedSafeState.live decks g before live) core.2.toSpending
    ⟨rfl,fun _ => le_refl _⟩⟩

#print axioms passes
#print axioms waiting
end SharedSafePriority
