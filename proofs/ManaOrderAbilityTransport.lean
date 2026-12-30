import ManaOrderDecisions
import ManaAbilityTransport

open Aeneas Aeneas.Std mtg_engine
namespace ManaOrderAbilityTransport
open ManaOrder ManaObservation ManaAbilityTransport

/-- Corresponding nonland sources pay the same typed costs and capture the same
    program. Their effects are compared only when that captured object resolves. -/
theorem announces {decks g h a b id payment targets} (same : State g h)
    (domain : ActivatedGlobal.Live decks g)
    (left : ActivatedAnnounceEffect.Effect g id payment targets a)
    (right : ActivatedAnnounceEffect.Effect h id payment targets b) : State a b := by
  obtain ⟨p,ability,paid,i,stack,member,identity,definition,cost,legal,lookup,push,frame⟩ := left
  obtain ⟨q,ability',paid',j,stack',member',identity',definition',cost',legal',lookup',push',frame'⟩ := right
  have before := ManaOrderTransport.seat_boards same
  rw [← DeploymentAPI.activation_seat,← DeploymentAPI.activation_seat] at before
  have hi : (ManaGame.boardAt g g.actor)[i.val]? = some p := by
    simpa only [ManaGame.boardAt,TurnCleanup.seatAt,InteractionCleanup.seatAt,InteractionInventory.actor_seat] using lookup
  have hj : (ManaGame.boardAt h g.actor)[j.val]? = some q := by
    rw [same.actor]
    simpa only [ManaGame.boardAt,TurnCleanup.seatAt,InteractionCleanup.seatAt,InteractionInventory.actor_seat] using lookup'
  obtain ⟨index,projected⟩ := ManaOrderDecisions.board_index same domain g.actor hi hj (identity.trans identity'.symm)
  have iSame : i = j := UScalar.eq_of_val_eq index
  subst j
  have nonland := ActivatedManaEvents.nonland definition
  have nonland' := ActivatedManaEvents.nonland definition'
  have raw : p = q := by
    have flag : ManaGame.land p = false := by apply Bool.eq_false_iff.mpr; simp [ManaGame.land,TwoDeck.land,or_assoc] at *; tauto
    have flag' : ManaGame.land q = false := by apply Bool.eq_false_iff.mpr; simp [ManaGame.land,TwoDeck.land,or_assoc] at *; tauto
    simpa only [permanent,flag,flag',Bool.false_eq_true,↓reduceIte] using projected
  subst q
  have abilitySame : ability = ability' := by simpa using definition.symm.trans definition'
  subst ability'
  have paidSame := paid_unique cost (by simpa only [pool_same same] using cost')
  subst paid'
  have stackEqual : stack = stack' := by
    apply alloc.vec.Vec.ext
    cases effect : ability.effect <;>
      simp only [ActivatedExecution.StackResult,effect] at push push' <;>
      simp only [push,push',same.stack,same.actor]
  have updated : Covers
      ((InteractionActivation.seat g).board.set i {p with tapped := paid.tapped}).val
      ((InteractionActivation.seat h).board.set i {p with tapped := paid.tapped}).val := by
    constructor
    · simp only [alloc.vec.Vec.set_val_eq,board,List.map_set]
      exact congrArg (fun xs => xs.set i.val (permanent {p with tapped := paid.tapped})) before.1
    · have l := (colors_set _ i.val p paid.tapped lookup nonland).1
      have r := (colors_set _ i.val p paid.tapped lookup' nonland).1
      change ManaColorResources.total _ ≤ ManaColorResources.total _
      rw [alloc.vec.Vec.set_val_eq,alloc.vec.Vec.set_val_eq,l,r]
      exact before.2
  have colors : ManaColorOrder.Covers
      ((InteractionActivation.seat g).board.set i {p with tapped := paid.tapped}).val
      ((InteractionActivation.seat h).board.set i {p with tapped := paid.tapped}).val := by
    have old := same.colors g.actor
    have l := colors_set _ i.val p paid.tapped lookup nonland
    have r := colors_set _ i.val p paid.tapped lookup' nonland
    have old' : ManaColorOrder.Covers (InteractionActivation.seat g).board.val
        (InteractionActivation.seat h).board.val := by
      have actors := same.actor
      cases ga : g.actor <;> cases hb : h.actor <;>
        simp_all [ManaGame.boardAt,TurnCleanup.seatAt,InteractionCleanup.seatAt,
          InteractionActivation.seat,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player]
    simpa only [alloc.vec.Vec.set_val_eq,ManaColorOrder.Covers] using And.intro ((Nat.le_of_eq l.1).trans (old'.1.trans (Nat.le_of_eq r.1.symm))) (fun color => (Nat.le_of_eq (l.2 color)).trans ((old'.2 color).trans (Nat.le_of_eq (r.2 color).symm)))
  rw [frame,frame']
  refine {same with
    priority := by rw [same.priority],
    mana := by rw [same.mana,same.actor],stack := stackEqual,triggers := same.triggers,
    life := ?_,hand := ?_,library := ?_,graveyard := ?_,boards := ?_,colors := ?_}
  all_goals
    intro player
    have life := same.life player
    have hand := same.hand player
    have library := same.library player
    have grave := same.graveyard player
    have board := same.boards player
    have oldColors := same.colors player
    cases actor : g.actor <;> cases player <;>
      simp_all [TurnCleanup.seatAt,InteractionCleanup.seatAt,ManaGame.boardAt,InteractionActivation.seat,
        TwoDeck.atPlayer,TwoDeck.player,OpeningTransition.actorIndex,Array.set_val_eq,← same.actor]

#print axioms announces
end ManaOrderAbilityTransport
