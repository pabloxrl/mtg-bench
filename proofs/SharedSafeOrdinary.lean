import SharedSafePass
import SharedSafeAnnouncements
import SharedSafeOpening
import SharedMenuMembership
import ActivatedPriorityActions

open Aeneas Aeneas.Std mtg_engine
namespace SharedSafeOrdinary
open SharedGlobal

@[step] theorem accepted (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (action : Action) (actions : alloc.vec.Vec Action) (actual : Game.legal_actions g = .ok actions)
    (member : action ∈ actions.val) (ordered : action ∈ SharedLegalMenu.menu g) :
    Game.apply g g.actor action ⦃ r => r.1 = .Ok () ∧ SharedSafeState.Valid (playerDecks decks) r.2 ⦄ := by
  have classification := SharedMenuMembership.member (playerDecks decks) g h.state.toCore action ordered
  rcases classification with old | activation
  · rcases old with land | cast | mana | pass | concession
    · obtain ⟨i,rfl⟩ := InteractionCastSelection.land_shape _ _ _ _ land.2
      exact SharedSafeAnnouncements.land decks g i h priority live actions actual member
    · have kind := ActivatedPriorityActions.cast_kind cast
      cases action <;> simp only [InteractionCastSelection.IsSpell] at kind
      all_goals try contradiction
      case CastPaid i payment =>
        exact SharedSafeAnnouncements.paid decks g i payment h priority live actions actual member
      case CastTargeted i payment targets =>
        exact SharedSafeAnnouncements.targeted decks g i payment targets h priority live actions actual member
    · obtain ⟨id,rfl⟩ := InteractionCastSelection.mana_shape _ _ _ mana
      exact SharedSafeAnnouncements.mana decks g id h priority live actions actual member
    · subst action
      exact SharedSafePass.accepted decks g h live priority actions actual member
    · subst action
      exact SharedSafeOpening.concede decks g h live actions actual member
  · obtain ⟨id,payment,targets,rfl⟩ := SharedMenuMembership.activation_shape g action activation
    exact SharedSafeAnnouncements.activation decks g id payment targets h priority live actions actual member

#print axioms accepted
end SharedSafeOrdinary
