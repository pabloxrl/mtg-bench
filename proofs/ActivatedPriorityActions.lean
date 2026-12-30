import ActivatedBasicMana
import ActivatedCastLegal
import ActivatedLand

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedPriorityActions
open OpeningTransition OpeningActions

theorem cast_kind {hand pool timing targets count action}
    (h : InteractionHandCastMenu.HandAction hand pool timing targets count action) :
    InteractionCastSelection.IsSpell action := by
  obtain ⟨index,hb,hi,eligible,pay,payable,member⟩ := h
  cases action <;> try trivial
  all_goals
    unfold InteractionCardCastMenu.cardChoices at member
    cases hab : (Mana.facts hand[index.val]!).ability <;> simp only [hab] at member
  all_goals
    simp [InteractionSpellCastMenu.casts,InteractionTargetMenu.choices,
      InteractionTargetMenu.seconds] at member
  all_goals try (split at member)
  all_goals try (split_ifs at member)
  all_goals simp_all [InteractionTargetMenu.choices,InteractionTargetMenu.seconds]

theorem sorcery_phase {g} (h : InteractionGameCastMenu.sorcery g = true) :
    g.priority_point = none ∧ (g.phase = .Main1 ∨ g.phase = .Main2) := by
  simp only [InteractionGameCastMenu.sorcery,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨by simpa using h.1.1.1.1,?_⟩
  have main := h.2
  cases phase : g.phase <;> simp_all [InteractionPriority.main]

@[step] theorem concede (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedInvariant.Domain decks g) (live : g.outcome = none)
    (priority : InteractionInvariant.HasPriority g) (member : Action.Concede ∈ SpellLegalMenu.menu g) :
    Game.apply g g.actor .Concede ⦃ r => r.1 = .Ok () ∧ ActivatedInvariant.Domain decks r.2 ∧ ActivatedResourceFrames.Frame g r.2 ⦄ := by
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.structural.inventory domain.structural.identities domain.structural.legacy domain.structural.triggers_empty live priority)
  have offered : Action.Concede ∈ actions.val := by simpa only [order] using member
  have actualStep : Game.apply g g.actor .Concede = .ok (.Ok (),
      {g with outcome := some {winner := Foundation.other g.actor,reason := .Concession}}) := by
    unfold Game.apply
    simp only [live,core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,
      ↓reduceIte,OpeningAPI.player_ne,ne_eq,not_true_eq_false,decide_false,bind_ok,actual]
    rw [contains_refines]
    simp [alloc.vec.Vec.deref,offered,player_index_exact,Foundation.player_other_refines]
    cases g.actor <;> rfl
  rw [actualStep,WP.spec_ok]
  exact ⟨rfl,⟨⟨domain.structural.inventory,⟨domain.structural.identities.below,domain.structural.identities.unique⟩,
    domain.structural.allocation,domain.structural.payload,⟨domain.structural.protocol.active,domain.structural.protocol.owner⟩,domain.structural.triggers_empty,domain.structural.legacy⟩,
    domain.bounds,domain.potential,⟨domain.resource.nonnegative,domain.resource.power,domain.resource.toughness⟩,domain.plain⟩,⟨rfl,rfl,rfl,fun _ => rfl,rfl,fun _ => List.Sublist.refl _,fun _ => rfl,rfl,rfl,rfl⟩⟩

/-- All priority announcements, including ordinary responses over existing
    ability snapshots, preserve the initialized combined physical domain. -/
@[step] theorem accepted_nonpass (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedInvariant.Domain decks g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (action : Action) (member : action ∈ SpellLegalMenu.menu g) (notpass : action ≠ .Pass) :
    Game.apply g g.actor action ⦃ r => r.1 = .Ok () ∧ ActivatedInvariant.Domain decks r.2 ∧ ActivatedResourceFrames.Frame g r.2 ⦄ := by
  have classification := ActivatedMenuMembership.member decks g domain.structural.inventory domain.structural.legacy action member
  rcases classification with old | activation
  · rcases old with land | cast | mana | pass | concession
    · obtain ⟨i,rfl⟩ := InteractionCastSelection.land_shape _ _ _ _ land.2
      obtain ⟨point,phase⟩ := sorcery_phase land.1
      exact ActivatedLand.plays decks g i domain live phase point member
    · have kind := cast_kind cast
      cases action <;> simp only [InteractionCastSelection.IsSpell] at kind
      all_goals try contradiction
      case CastPaid i payment =>
        apply WP.spec_mono (ActivatedCastLegal.paid decks g domain priority live i payment member)
        intro r h
        obtain ⟨hand,stack,next,_,_,_,state⟩ := h.2.2
        refine ⟨h.1,h.2.1,?_⟩
        rw [state]
        refine ⟨rfl,rfl,rfl,?_,rfl,?_,?_,rfl,rfl,rfl⟩
        all_goals
          intro j
          fin_cases j <;> cases actor : g.actor <;>
            simp [DeploymentAPI.seat,OpeningRound.get,actorFin,actorIndex,actor,Array.set_val_eq]
      case CastTargeted i payment targets =>
        apply WP.spec_mono (ActivatedCastLegal.targeted decks g domain priority live i payment targets member)
        intro r h
        obtain ⟨hand,stack,next,_,_,_,state⟩ := h.2.2
        refine ⟨h.1,h.2.1,?_⟩
        rw [state]
        refine ⟨rfl,rfl,rfl,?_,rfl,?_,?_,rfl,rfl,rfl⟩
        all_goals
          intro j
          fin_cases j <;> cases actor : g.actor <;>
            simp [DeploymentAPI.seat,OpeningRound.get,actorFin,actorIndex,actor,Array.set_val_eq]
    · obtain ⟨id,rfl⟩ := InteractionCastSelection.mana_shape _ _ _ mana
      exact ActivatedBasicMana.activates decks g id domain live priority member
    · exact False.elim (notpass pass)
    · subst action
      exact concede decks g domain live priority member
  · obtain ⟨id,payment,targets,rfl⟩ := SpellMenuMembership.activation_shape g action activation
    exact ActivatedInvariant.announces decks g id payment targets domain live priority member

#print axioms concede
#print axioms accepted_nonpass
end ActivatedPriorityActions
