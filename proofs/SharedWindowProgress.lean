import SharedPassProgress
import SharedLandProgress
import SharedPriorityProgress
import SharedManaProgress
import SharedActivationProgress
import SharedMenuMembership
import ActivatedPriorityActions

open Aeneas Aeneas.Std mtg_engine
namespace SharedWindowProgress
open SharedGlobal

@[step] theorem accepted (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (action : Action) (actions : alloc.vec.Vec Action) (actual : Game.legal_actions g = .ok actions)
    (member : action ∈ actions.val) (ordered : action ∈ SharedLegalMenu.menu g)
    (notConcede : action ≠ .Concede)
    (within : action = .Pass → g.priority.passed = false ∨ 0 < g.stack.length) :
    Game.apply g g.actor action ⦃ r => SharedProgressRank.withPass r.2 < SharedProgressRank.withPass g ⦄ := by
  have classification := SharedMenuMembership.member (playerDecks decks) g h.state.toCore action ordered
  rcases classification with old | activation
  · rcases old with land | cast | mana | pass | concession
    · obtain ⟨i,rfl⟩ := InteractionCastSelection.land_shape _ _ _ _ land.2
      exact SharedLandProgress.legal (playerDecks decks) g i actions h.state.toSpending h.state.protocol priority live actual member
    · have kind := ActivatedPriorityActions.cast_kind cast
      cases action <;> simp only [InteractionCastSelection.IsSpell] at kind
      all_goals try contradiction
      case CastPaid i payment =>
        exact SharedPriorityProgress.paid decks g i payment h priority live actions actual member
      case CastTargeted i payment targets =>
        exact SharedPriorityProgress.targeted decks g i payment targets h priority live actions actual member
    · obtain ⟨id,rfl⟩ := InteractionCastSelection.mana_shape _ _ _ mana
      exact SharedManaProgress.legal (playerDecks decks) g id actions h.state.toSpending h.state.protocol priority live actual member
    · subst action
      rcases within rfl with first | nonempty
      · exact SharedPriorityProgress.waiting decks g h priority live actions actual member first
      · cases passed : g.priority.passed with
        | false => exact SharedPriorityProgress.waiting decks g h priority live actions actual member passed
        | true => exact SharedPassProgress.resolves decks g h priority live actions actual member passed nonempty
    · subst action
      exact False.elim (notConcede rfl)
  · obtain ⟨id,payment,targets,rfl⟩ := SharedMenuMembership.activation_shape g action activation
    exact SharedActivationProgress.legal (playerDecks decks) g id payment targets actions h.state.toSpending h.state.protocol priority live actual member

#print axioms accepted
end SharedWindowProgress
