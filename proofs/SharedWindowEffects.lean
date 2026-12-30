import SharedPassSpec
import SharedWindowHistory
import SharedPriorityShape
import SharedLandProgress
import SharedPriorityProgress
import SharedManaProgress
import SharedActivationProgress
import SharedMenuMembership
import ActivatedPriorityActions

open Aeneas Aeneas.Std mtg_engine
namespace SharedWindowEffects
open SharedGlobal

/-- Exact selected priority effects. The pass that advances an empty-stack
phase is deliberately outside this relation, with separate boundary semantics. -/
def Effect (g : Game) (action : Action) (r : Game) : Prop :=
  match action with
  | .PlayLand i => DeploymentAPI.Effect g i true [] r
  | .CastPaid i payment => ActivatedPriorityEffect.Cast g i payment .None r
  | .CastTargeted i payment targets => ActivatedPriorityEffect.Cast g i payment targets r
  | .ActivateMana id => InteractionManaInvariant.Effect g id r
  | .Activate id payment targets => ActivatedAnnounceEffect.Effect g id payment targets r
  | .PlaceTrigger i targets => SharedTriggerSpec.Placed g i targets r
  | .RemoveUnplaceableTrigger i => SharedTriggerSpec.Removed g i r
  | .Pass => if g.priority.passed then SharedPassSpec.Resolved g r else
      r = {g with actor := InteractionPriority.other g.actor, priority := {g.priority with holder := InteractionPriority.other g.actor, passed := true}}
  | _ => False

@[step] theorem ordinary (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (action : Action) (actions : alloc.vec.Vec Action) (actual : Game.legal_actions g = .ok actions)
    (member : action ∈ actions.val) (ordered : action ∈ SharedLegalMenu.menu g)
    (notConcede : action ≠ .Concede)
    (within : action = .Pass → g.priority.passed = false ∨ 0 < g.stack.length) :
    Game.apply g g.actor action ⦃ r => Effect g action r.2 ⦄ := by
  have classification := SharedMenuMembership.member (playerDecks decks) g h.state.toCore action ordered
  rcases classification with old | activation
  · rcases old with land | cast | mana | pass | concession
    · obtain ⟨i,rfl⟩ := InteractionCastSelection.land_shape _ _ _ _ land.2
      exact SharedLandSpec.plays (playerDecks decks) g i actions h.state.toSpending h.state.protocol priority live actual member
    · have kind := ActivatedPriorityActions.cast_kind cast
      cases action <;> simp only [InteractionCastSelection.IsSpell] at kind
      all_goals try contradiction
      case CastPaid i payment =>
        exact SharedCastSpec.paid (playerDecks decks) g i payment actions h.state.toSpending h.state.protocol priority live actual member
      case CastTargeted i payment targets =>
        exact SharedCastSpec.targeted (playerDecks decks) g i payment targets actions h.state.toSpending h.state.protocol priority live actual member
    · obtain ⟨id,rfl⟩ := InteractionCastSelection.mana_shape _ _ _ mana
      exact SharedManaSpec.activates (playerDecks decks) g id actions h.state.toSpending h.state.protocol priority live actual member
    · subst action
      cases passed : g.priority.passed with
      | false =>
        have empty := TriggerMenu.ordinary_empty g actions .Pass live actual member (by simp [TriggerMenu.PlacementChoice])
        have holder := h.state.protocol.ordinary (SharedProtocol.empty g.triggers empty) priority
        rw [InteractionPass.waiting g actions live actual member holder passed,WP.spec_ok]
        simp [Effect,passed]
      | true =>
        have nonempty : 0 < g.stack.length := by simpa [passed] using within rfl
        simpa only [Effect,passed,↓reduceIte] using
          SharedPassSpec.resolves decks g h priority live actions actual member passed nonempty
    · subst action
      exact False.elim (notConcede rfl)
  · obtain ⟨id,payment,targets,rfl⟩ := SharedMenuMembership.activation_shape g action activation
    exact SharedActivationSpec.announces (playerDecks decks) g id payment targets actions h.state.toSpending h.state.protocol priority live actual member

@[step] theorem accepted (decks : Fin 2 → cards.Deck) (g : Game) (h : Live decks g)
    (live : g.outcome = none) (action : Action) (actions : alloc.vec.Vec Action)
    (menu : Game.legal_actions g = .ok actions) (member : action ∈ actions.val)
    (within : SharedWindowHistory.Within g action) :
    Game.apply g g.actor action ⦃ r => Effect g action r.2 ⦄ := by
  by_cases pending : TriggerOrder.owner g.triggers ≠ none
  · have offered := SharedTriggerMenu.legal (playerDecks decks) g h.state.toState live
        (SharedProtocol.actor g h.state.protocol pending)
    rw [menu,WP.spec_ok] at offered
    rcases offered.2 action member with concede | owned
    · exact False.elim (within.1 concede)
    · cases action <;> simp only [SharedTriggerCaptureMenu.Owned] at owned
      all_goals try contradiction
      case PlaceTrigger index targets =>
        exact SharedTriggerSpec.places decks g index targets actions h pending live menu member
      case RemoveUnplaceableTrigger index =>
        exact SharedTriggerSpec.removes decks g index actions h pending live menu member
  · have priority := within.2.resolve_left pending
    have batch := SharedInterfaceMenu.empty g (by simpa using pending)
    have ordered := SharedLegalMenu.from_core (playerDecks decks) g h.state.toCore batch live priority.1
    rw [menu,WP.spec_ok] at ordered
    exact ordinary decks g h live priority.1 action actions menu member
      (by simpa only [ordered.2] using member) within.1 priority.2

#print axioms ordinary
#print axioms accepted
end SharedWindowEffects
