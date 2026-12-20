import InteractionPassEffect
import InteractionManaInvariant

open Aeneas Aeneas.Std mtg_engine
namespace InteractionActionEffect
open DeploymentAPI InteractionPriorityActions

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
    stack.val = g.stack.val ++ [{card := (seat g).hand.val[i.val]!,controller := g.actor,targets}] ∧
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

/-- Independent exact effects for priority decisions; spell payments and targets
    remain separate typed choices and mana abilities bypass the stack. -/
def Effect (g : Game) (action : Action) (r : Game) : Prop :=
  match action with
  | .PlayLand i => DeploymentAPI.Effect g i true [] r
  | .CastPaid i payment => Cast g i payment .None r
  | .CastTargeted i payment targets => Cast g i payment targets r
  | .ActivateMana id => InteractionManaInvariant.Effect g id r
  | .Pass => InteractionPassEffect.Effect g r
  | .Concede => r = {g with outcome := some ⟨some (Foundation.other g.actor),.Concession⟩}
  | _ => False

@[step] theorem accepted {decks g} (h : TurnPreserve.Inv decks g)
    (window : InteractionControl.Window g) (priority : InteractionInvariant.HasPriority g)
    (live : g.outcome = none) (actions : alloc.vec.Vec Action) (actual : Game.legal_actions g = .ok actions)
    (action : Action) (member : action ∈ actions.val) :
    Game.apply g g.actor action ⦃ r => Effect g action r.2 ⦄ := by
  have phase := InteractionControl.priority_phase window priority
  have menu := InteractionCastInvariant.menu h.toInv live priority
  rw [actual,WP.spec_ok] at menu
  rcases (menu action).mp member with land | cast | mana | pass | concede
  · obtain ⟨i,rfl⟩ := InteractionCastSelection.land_shape _ _ _ _ land.2
    obtain ⟨point,main⟩ := sorcery_phase land.1
    have domain := DeploymentInvariant.domain h.toInv main point live
    have order := DeploymentAPI.domain_menu g domain
    rw [actual,WP.spec_ok] at order
    apply WP.spec_mono (DeploymentInvariant.play_valid h.toInv main point live i (by rw [← order]; exact member))
    exact fun _ hr => hr.2.2
  · have kind := cast_kind cast
    cases action <;> simp only [InteractionCastSelection.IsSpell] at kind
    all_goals try contradiction
    case CastPaid i payment =>
      apply WP.spec_mono (InteractionCastInvariant.paid h phase priority live actions actual i payment member)
      exact fun _ hr => cast_effect hr.2.2
    case CastTargeted i payment targets =>
      apply WP.spec_mono (InteractionCastInvariant.targeted h phase priority live actions actual i payment targets member)
      exact fun _ hr => cast_effect hr.2.2
  · obtain ⟨id,rfl⟩ := InteractionCastSelection.mana_shape _ _ _ mana
    apply WP.spec_mono (InteractionManaInvariant.effect h phase priority live actions actual id member)
    exact fun _ hr => hr.2
  · subst action
    exact InteractionPassEffect.accepted h window priority live
  · subst action
    apply WP.spec_mono (TurnOutcomes.concede h.toInv live)
    exact fun _ hr => hr.2

end InteractionActionEffect
