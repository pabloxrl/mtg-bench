import SharedGlobalPass
import SharedGlobalAnnouncements
import SharedGlobalOpening
import SharedMenuMembership
import ActivatedPriorityActions

open Aeneas Aeneas.Std mtg_engine
namespace SharedGlobalOrdinary
open SharedGlobal

@[step] theorem accepted (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (action : Action) (actions : alloc.vec.Vec Action) (actual : Game.legal_actions g = .ok actions)
    (member : action ∈ actions.val) (ordered : action ∈ SharedLegalMenu.menu g) :
    Game.apply g g.actor action ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  have classification := SharedMenuMembership.member (playerDecks decks) g h.state.toCore action ordered
  rcases classification with old | activation
  · rcases old with land | cast | mana | pass | concession
    · obtain ⟨i,rfl⟩ := InteractionCastSelection.land_shape _ _ _ _ land.2
      exact SharedGlobalAnnouncements.land decks g i h priority live actions actual member
    · have kind := ActivatedPriorityActions.cast_kind cast
      cases action <;> simp only [InteractionCastSelection.IsSpell] at kind
      all_goals try contradiction
      case CastPaid i payment =>
        exact SharedGlobalAnnouncements.paid decks g i payment h priority live actions actual member
      case CastTargeted i payment targets =>
        exact SharedGlobalAnnouncements.targeted decks g i payment targets h priority live actions actual member
    · obtain ⟨id,rfl⟩ := InteractionCastSelection.mana_shape _ _ _ mana
      exact SharedGlobalAnnouncements.mana decks g id h priority live actions actual member
    · subst action
      exact SharedGlobalPass.accepted decks g h live priority actions actual member
    · subst action
      exact SharedGlobalOpening.concede decks g live actions actual member
  · obtain ⟨id,payment,targets,rfl⟩ := SharedMenuMembership.activation_shape g action activation
    exact SharedGlobalAnnouncements.activation decks g id payment targets h priority live actions actual member

#print axioms accepted
end SharedGlobalOrdinary
