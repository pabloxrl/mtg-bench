import ActivatedTightAnnouncements

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedTightMenu
open OpeningTransition OpeningActions ActivatedTightPriority

@[step] theorem concede (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTightPriority.Domain decks g) (live : g.outcome = none)
    (priority : InteractionInvariant.HasPriority g) (member : Action.Concede ∈ SpellLegalMenu.menu g) :
    Game.apply g g.actor .Concede ⦃ r => r.1 = .Ok () ∧ ActivatedTightPriority.Domain decks r.2 ⦄ := by
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.live.combat.turn.state.core.structural.inventory domain.live.combat.turn.state.core.structural.identities domain.live.combat.turn.state.core.structural.legacy domain.live.combat.turn.state.core.structural.triggers_empty live priority)
  have offered : Action.Concede ∈ actions.val := by simpa only [order] using member
  have actualStep : Game.apply g g.actor .Concede = .ok (.Ok (),
      {g with outcome := some {winner := Foundation.other g.actor,reason := .Concession}}) := by
    unfold Game.apply
    simp only [live,core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,
      ↓reduceIte,OpeningAPI.player_ne,ne_eq,not_true_eq_false,decide_false,bind_ok,actual]
    rw [contains_refines]
    simp [alloc.vec.Vec.deref,offered,player_index_exact,Foundation.player_other_refines]
    cases g.actor <;> rfl
  have preserved := ActivatedLiveDomain.announces decks g domain.live priority live .Concede member (by simp)
  rw [actualStep,WP.spec_ok] at preserved ⊢
  exact ⟨preserved.1,preserved.2,domain.tight⟩

@[step] theorem announces (decks : Player → cards.Deck) (g : Game)
    (domain : Domain decks g) (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (action : Action) (member : action ∈ SpellLegalMenu.menu g) (notpass : action ≠ .Pass) :
    Game.apply g g.actor action ⦃ r => r.1 = .Ok () ∧ Domain decks r.2 ⦄ := by
  have classification := ActivatedMenuMembership.member decks g domain.live.combat.turn.state.core.structural.inventory domain.live.combat.turn.state.core.structural.legacy action member
  rcases classification with old | activation
  · rcases old with land | cast | mana | pass | concession
    · obtain ⟨i,rfl⟩ := InteractionCastSelection.land_shape _ _ _ _ land.2
      obtain ⟨point,phase⟩ := ActivatedPriorityActions.sorcery_phase land.1
      exact ActivatedTightAnnouncements.land decks g domain live phase point i member
    · have kind := ActivatedPriorityActions.cast_kind cast
      cases action <;> simp only [InteractionCastSelection.IsSpell] at kind
      all_goals try contradiction
      case CastPaid i payment => exact ActivatedTightPriority.paid decks g domain live priority i payment member
      case CastTargeted i payment targets => exact ActivatedTightAnnouncements.targeted decks g domain live priority i payment targets member
    · obtain ⟨id,rfl⟩ := InteractionCastSelection.mana_shape _ _ _ mana
      exact ActivatedTightAnnouncements.basic decks g domain live priority id member
    · exact False.elim (notpass pass)
    · subst action
      exact concede decks g domain live priority member
  · obtain ⟨id,payment,targets,rfl⟩ := SpellMenuMembership.activation_shape g action activation
    exact ActivatedTightPriority.activates decks g domain live priority id payment targets member

#print axioms concede
#print axioms announces
end ActivatedTightMenu
