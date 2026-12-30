import InteractionWaitInvariant
import SpellMenuMembership

open Aeneas Aeneas.Std mtg_engine
namespace InteractionCastInvariant
open DeploymentAPI

theorem menu {decks g} (h : DeploymentInvariant.Inv decks g) (live : g.outcome = none)
    (priority : InteractionInvariant.HasPriority g) :
    Game.legal_actions g ⦃ r => ∀ action, action ∈ r.val → SpellMenuMembership.Member g action ⦄ := by
  have boards : ∀ p, (TwoDeck.atPlayer g.seats p).board.length ≤ 40 := by
    intro p
    simpa [TwoDeck.abstract,TwoDeck.seat] using (h.valid.1 p).2.2.2.2.2.1
  have cards : ∀ player, ∀ p ∈ (TwoDeck.atPlayer g.seats player).board.val, p.card.val < 52 := by
    intro player p hp
    exact ((h.valid.1 player).2.2.2.2.2.2 _ (List.mem_map.mpr ⟨p,hp,rfl⟩)).1
  apply WP.spec_mono (SpellLegalMenu.legal g live h.triggers_empty priority
    (fun i => by fin_cases i; exact boards .one; exact boards .two)
    (fun i => by fin_cases i; exact cards .one; exact cards .two)
    (by intro i p hp q hq same
        fin_cases i
        · exact CombatInvariant.board_id_unique h .One p q hp hq same
        · exact CombatInvariant.board_id_unique h .Two p q hp hq same)
    (by simpa only [InteractionInventory.actor_seat] using boards (TwoDeck.player g.actor))
    (by simpa only [InteractionInventory.actor_seat] using cards (TwoDeck.player g.actor)) ?_ ?_)
  · intro r hr action member
    apply SpellMenuMembership.member _ g (SpellInventoryBridge.conserved h.valid) (by
      intro c member
      apply DeploymentInvariant.hand_registered h (TwoDeck.player g.actor) _
      exact List.mem_map.mpr ⟨c,by simpa [activation_seat,seat_at] using member,rfl⟩) action
    simpa only [hr.2] using member
  · simpa [TwoDeck.abstract,TwoDeck.seat,activation_seat,seat_at] using
      (h.valid.1 (TwoDeck.player g.actor)).2.2.1
  · intro c member
    apply DeploymentInvariant.hand_registered h (TwoDeck.player g.actor) _
    exact List.mem_map.mpr ⟨c,by simpa [activation_seat,seat_at] using member,rfl⟩

theorem preserves {decks g r i payment targets} (h : TurnPreserve.Inv decks g)
    (phase : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (hi : i.val < (seat g).hand.val.length)
    (eligible : InteractionCastTiming.eligible (seat g).hand.val[i.val]! (InteractionGameCastMenu.sorcery g) = true)
    (effect : CastEffect g i payment targets r) : TurnPreserve.Inv decks r := by
  refine ⟨DeploymentInvariant.priority_cast_preserves h.toInv phase priority live i payment targets r hi eligible effect,?_,TurnFrames.cast_permanents h.permanents effect⟩
  apply TurnFrames.frame_budget h.draws live (TurnFrames.cast_frame effect)
  obtain ⟨_,_,_,_,_,_,rfl⟩ := effect
  exact fun hp => hp

/-- Legal CastPaid choices use their actual payment and target commitment in every supported priority window. -/
@[step] theorem paid {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (actions : alloc.vec.Vec Action) (actual : Game.legal_actions g = .ok actions)
    (i : Usize) (payment : interaction.ManaPool)
    (member : Action.CastPaid i payment ∈ actions.val) :
    Game.apply g g.actor (.CastPaid i payment) ⦃ r => r.1 = .Ok () ∧
      TurnPreserve.Inv decks r.2 ∧ CastEffect g i payment .None r.2 ⦄ := by
  have members := menu h.toInv live priority
  rw [actual,WP.spec_ok] at members
  have selected := InteractionCastSelection.expanded_member_spell g (.CastPaid i payment) trivial (members _ member)
  obtain ⟨hi,eligible,payable,nondamage⟩ := InteractionCastSelection.paid _ _ _ _ _ i payment selected
  obtain ⟨next,paid⟩ := InteractionCastSelection.payment _ payment _ payable
  have cost : (InteractionActivation.seat g).hand.val[i.val]! = (InteractionActivation.seat g).hand.val[i.val]'hi := by
    simp only [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
  have hand : (InteractionActivation.seat g).hand.length ≤ 40 := by
    simpa [TwoDeck.abstract,TwoDeck.seat,activation_seat,seat_at] using
      (h.valid.1 (TwoDeck.player g.actor)).2.2.1
  have card : ((InteractionActivation.seat g).hand.val[i.val]'hi).val < 52 := by
    apply DeploymentInvariant.hand_registered h.toInv (TwoDeck.player g.actor) _
    refine List.mem_map.mpr ⟨_,?_,rfl⟩
    simpa [activation_seat,seat_at] using List.getElem_mem hi
  have stack : g.stack.length ≤ 80 := by
    simpa [TwoDeck.abstract] using DeploymentState.stack_bound h.valid
  apply WP.spec_mono (InteractionCasting.creature_cast g i payment next actions live
    (InteractionWaitInvariant.holder h.toInv phase priority) actual member hand hi (by omega) stack
    (by simpa only [cost] using paid))
  rintro ⟨result,r⟩ ⟨ok,hand,stack,hh,hs,frame⟩
  have effect : CastEffect g i payment .None r := by
    refine ⟨hand,stack,next,?_,?_,?_,?_⟩
    · simpa using paid
    · simpa using hh
    · rw [← cost] at hs
      simpa using hs
    · simpa using frame
  exact ⟨ok,preserves h phase priority live (by simpa using hi) (by simpa using eligible) effect,effect⟩

/-- Legal CastTargeted choices use their actual payment and target commitment in every supported priority window. -/
@[step] theorem targeted {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (actions : alloc.vec.Vec Action) (actual : Game.legal_actions g = .ok actions)
    (i : Usize) (payment : interaction.ManaPool) (targets : Targets)
    (member : Action.CastTargeted i payment targets ∈ actions.val) :
    Game.apply g g.actor (.CastTargeted i payment targets) ⦃ r => r.1 = .Ok () ∧
      TurnPreserve.Inv decks r.2 ∧ CastEffect g i payment targets r.2 ⦄ := by
  have members := menu h.toInv live priority
  rw [actual,WP.spec_ok] at members
  have selected := InteractionCastSelection.expanded_member_spell g (.CastTargeted i payment targets) trivial (members _ member)
  obtain ⟨hi,eligible,payable,choices,announced⟩ := InteractionCastSelection.targeted _ _ _ _ _ i payment targets selected
  obtain ⟨next,paid⟩ := InteractionCastSelection.payment _ payment _ payable
  have cost : (InteractionActivation.seat g).hand.val[i.val]! = (InteractionActivation.seat g).hand.val[i.val]'hi := by
    simp only [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
  have hand : (InteractionActivation.seat g).hand.length ≤ 40 := by
    simpa [TwoDeck.abstract,TwoDeck.seat,activation_seat,seat_at] using
      (h.valid.1 (TwoDeck.player g.actor)).2.2.1
  have card : ((InteractionActivation.seat g).hand.val[i.val]'hi).val < 52 := by
    apply DeploymentInvariant.hand_registered h.toInv (TwoDeck.player g.actor) _
    refine List.mem_map.mpr ⟨_,?_,rfl⟩
    simpa [activation_seat,seat_at] using List.getElem_mem hi
  have stack : g.stack.length ≤ 80 := by
    simpa [TwoDeck.abstract] using DeploymentState.stack_bound h.valid
  apply WP.spec_mono (InteractionCasting.targeted_cast g i payment next targets actions live
    (InteractionWaitInvariant.holder h.toInv phase priority) actual member hand hi (by omega) stack
    (by simpa only [cost] using paid))
  rintro ⟨result,r⟩ ⟨ok,hand,stack,hh,hs,frame⟩
  have effect : CastEffect g i payment targets r := by
    refine ⟨hand,stack,next,?_,?_,?_,?_⟩
    · simpa using paid
    · simpa using hh
    · rw [← cost] at hs
      simpa using hs
    · simpa using frame
  exact ⟨ok,preserves h phase priority live (by simpa using hi) (by simpa using eligible) effect,effect⟩

end InteractionCastInvariant
