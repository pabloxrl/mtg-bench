import InteractionControlFrames
import InteractionPriorityActions

open Aeneas Aeneas.Std mtg_engine
namespace InteractionControlActions
open InteractionControlFrames DeploymentAPI InteractionPriorityActions

theorem cast_frame {g r i payment targets} (effect : CastEffect g i payment targets r) : Frame g r := by
  obtain ⟨hand,stack,next,paid,cards,spells,rfl⟩ := effect
  exact ⟨rfl,rfl,rfl⟩

/-- Priority choices preserve the underlying turn stage and damage-step marker;
    their payment, stack and source effects remain explicit in other contracts. -/
@[step] theorem nonpass_frame {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (actions : alloc.vec.Vec Action) (actual : Game.legal_actions g = .ok actions)
    (action : Action) (member : action ∈ actions.val) (notpass : action ≠ .Pass) :
    Game.apply g g.actor action ⦃ r => Frame g r.2 ⦄ := by
  have menu := InteractionCastInvariant.menu h.toInv live priority
  rw [actual,WP.spec_ok] at menu
  rcases (menu action).mp member with land | cast | mana | pass | concede
  · obtain ⟨i,rfl⟩ := InteractionCastSelection.land_shape _ _ _ _ land.2
    obtain ⟨point,main⟩ := sorcery_phase land.1
    have domain := DeploymentInvariant.domain h.toInv main point live
    have order := DeploymentAPI.domain_menu g domain
    rw [actual,WP.spec_ok] at order
    apply WP.spec_mono (DeploymentInvariant.play_valid h.toInv main point live i (by rw [← order]; exact member))
    rintro ⟨result,r⟩ ⟨ok,valid,_,_,hand,board,next,cards,objects,number,rfl⟩
    exact ⟨rfl,rfl,rfl⟩
  · have kind := cast_kind cast
    cases action <;> simp only [InteractionCastSelection.IsSpell] at kind
    all_goals try contradiction
    case CastPaid i payment =>
      apply WP.spec_mono (InteractionCastInvariant.paid h phase priority live actions actual i payment member)
      exact fun _ hr => cast_frame hr.2.2
    case CastTargeted i payment targets =>
      apply WP.spec_mono (InteractionCastInvariant.targeted h phase priority live actions actual i payment targets member)
      exact fun _ hr => cast_frame hr.2.2
  · obtain ⟨id,rfl⟩ := InteractionCastSelection.mana_shape _ _ _ mana
    apply WP.spec_mono (InteractionManaInvariant.activates_detailed h phase priority live actions actual id member)
    rintro ⟨result,r⟩ ⟨ok,valid,n,next,rfl⟩
    exact ⟨rfl,rfl,rfl⟩
  · exact False.elim (notpass pass)
  · subst action
    apply WP.spec_mono (TurnOutcomes.concede h.toInv live)
    rintro ⟨result,r⟩ ⟨ok,rfl⟩
    exact ⟨rfl,rfl,rfl⟩

@[step] theorem nonpass {decks g} (h : TurnPreserve.Inv decks g)
    (window : InteractionControl.Window g) (priority : InteractionInvariant.HasPriority g)
    (live : g.outcome = none) (actions : alloc.vec.Vec Action) (actual : Game.legal_actions g = .ok actions)
    (action : Action) (member : action ∈ actions.val) (notpass : action ≠ .Pass) :
    Game.apply g g.actor action ⦃ r => InteractionControl.Compatible r.2 ∧
      r.2.phase ≠ .Mulligan ∧ r.2.phase ≠ .Bottom ⦄ := by
  have phase := InteractionControl.priority_phase window priority
  apply WP.spec_mono (nonpass_frame h phase priority live actions actual action member notpass)
  intro r frame
  exact ⟨InteractionControlFrames.priority window priority frame,
    frame.1 ▸ phase.1,frame.1 ▸ phase.2.1⟩

end InteractionControlActions
