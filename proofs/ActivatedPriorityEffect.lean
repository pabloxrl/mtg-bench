import ActivatedBasicEffect

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedPriorityEffect
open DeploymentAPI ActivatedGlobal

/-- Cost constraints and remaining mana are mathematical equalities, rather
    than a call to the extracted payment implementation. -/
def Cast (g : Game) (i : Usize) (payment : interaction.ManaPool) (targets : Targets) (r : Game) : Prop :=
  ∃ (hand : alloc.vec.Vec cards.Card) (stack : alloc.vec.Vec StackSpell) (next : interaction.ManaPool),
    InteractionMana.genericPaid (Mana.facts (seat g).hand.val[i.val]!).cost payment 6 =
      (Mana.facts (seat g).hand.val[i.val]!).cost.generic.val ∧
    (∀ j, j < 6 →
      InteractionMana.required (Mana.facts (seat g).hand.val[i.val]!).cost j ≤ (InteractionMana.amounts payment)[j]! ∧
      (InteractionMana.amounts next)[j]! + (InteractionMana.amounts payment)[j]! =
        (InteractionMana.amounts (InteractionActivation.pool g))[j]!) ∧
    hand.val = (seat g).hand.val.eraseIdx i.val ∧
    stack.val = g.stack.val ++ [{ability := none, card := (seat g).hand.val[i.val]!,controller := g.actor,targets}] ∧
    r = {g with
      seats := g.seats.set (OpeningTransition.actorIndex g.actor) {seat g with hand},
      mana := g.mana.set (OpeningTransition.actorIndex g.actor) next,
      stack, priority := {g.priority with passed := false}}

theorem cast_effect {g i payment targets r} (effect : CastEffect g i payment targets r) :
    Cast g i payment targets r := by
  obtain ⟨hand,stack,next,paid,cards,spells,frame⟩ := effect
  have pure := InteractionMana.pay_refines (InteractionActivation.pool g) payment (Mana.facts (seat g).hand.val[i.val]!).cost
  rw [paid,WP.spec_ok] at pure
  exact ⟨hand,stack,next,pure.1,pure.2,cards,spells,frame⟩

/-- Priority actions retain typed cost, target and effect semantics; only
    non-mana activations capture a stack payload. -/
def Effect (g : Game) (action : Action) (r : Game) : Prop :=
  match action with
  | .PlayLand i => DeploymentAPI.Effect g i true [] r
  | .CastPaid i payment => Cast g i payment .None r
  | .CastTargeted i payment targets => Cast g i payment targets r
  | .ActivateMana id => InteractionManaInvariant.Effect g id r
  | .Activate id payment targets => ActivatedAnnounceEffect.Effect g id payment targets r
  | .Pass => ActivatedPassEffect.Effect g r
  | .Concede => r = {g with outcome := some ⟨some (Foundation.other g.actor),.Concession⟩}
  | _ => False

@[step] theorem concede (g : Game) (live : g.outcome = none)
    (actions : alloc.vec.Vec Action) (actual : Game.legal_actions g = .ok actions)
    (member : Action.Concede ∈ actions.val) :
    Game.apply g g.actor .Concede ⦃ r => Effect g .Concede r.2 ⦄ := by
  unfold Game.apply
  simp only [live,core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,
    ↓reduceIte,OpeningAPI.player_ne,ne_eq,not_true_eq_false,decide_false,bind_ok,actual]
  rw [OpeningActions.contains_refines]
  simp [alloc.vec.Vec.deref,member,OpeningTransition.player_index_exact,Foundation.player_other_refines,Effect]
  cases g.actor <;> rfl

@[step] theorem accepted (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (action : Action) (member : action ∈ SpellLegalMenu.menu g) :
    Game.apply g g.actor action ⦃ r => Effect g action r.2 ⦄ := by
  have domain := h.state.live.combat.turn.state.core
  have classification := ActivatedMenuMembership.member (playerDecks decks) g domain.structural.inventory domain.structural.legacy action member
  rcases classification with old | activation
  · rcases old with land | cast | mana | pass | concession
    · obtain ⟨i,rfl⟩ := InteractionCastSelection.land_shape _ _ _ _ land.2
      obtain ⟨point,phase⟩ := ActivatedPriorityActions.sorcery_phase land.1
      apply WP.spec_mono (ActivatedBasicEffect.land (playerDecks decks) g i domain live phase point member)
      exact fun _ result => result.2
    · have kind := ActivatedPriorityActions.cast_kind cast
      cases action <;> simp only [InteractionCastSelection.IsSpell] at kind
      all_goals try contradiction
      case CastPaid i payment =>
        apply WP.spec_mono (ActivatedCastLegal.paid (playerDecks decks) g domain priority live i payment member)
        exact fun _ result => cast_effect result.2.2
      case CastTargeted i payment targets =>
        apply WP.spec_mono (ActivatedCastLegal.targeted (playerDecks decks) g domain priority live i payment targets member)
        exact fun _ result => cast_effect result.2.2
    · obtain ⟨id,rfl⟩ := InteractionCastSelection.mana_shape _ _ _ mana
      apply WP.spec_mono (ActivatedBasicEffect.mana (playerDecks decks) g id domain live priority member)
      exact fun _ result => result.2
    · subst action
      exact ActivatedPassEffect.passes decks g h live priority member
    · subst action
      obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
        (SpellLegalMenu.from_physical_inventory (playerDecks decks) g domain.structural.inventory domain.structural.identities domain.structural.legacy domain.structural.triggers_empty live priority)
      exact concede g live actions actual (by simpa only [order] using member)
  · obtain ⟨id,payment,targets,rfl⟩ := SpellMenuMembership.activation_shape g action activation
    apply WP.spec_mono (ActivatedAnnounceEffect.announces (playerDecks decks) g id payment targets
      domain.structural live priority member (ActivatedPotential.capacity g domain.potential))
    exact fun _ result => result.2

#print axioms accepted
end ActivatedPriorityEffect
