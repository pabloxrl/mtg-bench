import ActivatedHealthyActions

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedHealthy
open ActivatedGlobal

@[step] theorem priority_actions (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (health : Valid g) (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (action : Action) (member : action ∈ SpellLegalMenu.menu g) :
    Game.apply g g.actor action ⦃ r => Valid r.2 ⦄ := by
  have domain := h.state.live.combat.turn.state.core
  have classification := ActivatedMenuMembership.member (playerDecks decks) g domain.structural.inventory domain.structural.legacy action member
  rcases classification with old | activation
  · rcases old with land | cast | mana | pass | concession
    · obtain ⟨i,rfl⟩ := InteractionCastSelection.land_shape _ _ _ _ land.2
      obtain ⟨point,phase⟩ := ActivatedPriorityActions.sorcery_phase land.1
      exact land_action (playerDecks decks) g domain health live phase point i member
    · have kind := ActivatedPriorityActions.cast_kind cast
      apply WP.spec_mono (ActivatedPriorityEffect.accepted decks g h priority live action member)
      intro r effect
      cases action <;> simp only [InteractionCastSelection.IsSpell] at kind
      all_goals try contradiction
      case CastPaid i payment => exact ActivatedHealthy.cast g r.2 health i payment .None effect
      case CastTargeted i payment targets => exact ActivatedHealthy.cast g r.2 health i payment targets effect
    · obtain ⟨id,rfl⟩ := InteractionCastSelection.mana_shape _ _ _ mana
      apply WP.spec_mono (ActivatedPriorityEffect.accepted decks g h priority live (.ActivateMana id) member)
      exact fun r effect => ActivatedHealthy.mana g r.2 health id effect
    · subst action
      exact passes decks g h health live priority member
    · subst action
      apply WP.spec_mono (ActivatedPriorityEffect.accepted decks g h priority live .Concede member)
      intro r effect
      change r.2 = _ at effect
      rw [effect]
      exact health
  · obtain ⟨id,payment,targets,rfl⟩ := SpellMenuMembership.activation_shape g action activation
    apply WP.spec_mono (ActivatedPriorityEffect.accepted decks g h priority live (.Activate id payment targets) member)
    exact fun r effect => ActivatedHealthy.activation g r.2 health id payment targets effect

#print axioms priority_actions
end ActivatedHealthy
