import ManaSourceTransport

open Aeneas Aeneas.Std mtg_engine
namespace ManaCastTransport
open ManaView ManaObservation

theorem remaining_unique (pool payment left right : interaction.ManaPool)
    (a : ∀ i, i < 6 → (InteractionMana.amounts left)[i]! + (InteractionMana.amounts payment)[i]! = (InteractionMana.amounts pool)[i]!)
    (b : ∀ i, i < 6 → (InteractionMana.amounts right)[i]! + (InteractionMana.amounts payment)[i]! = (InteractionMana.amounts pool)[i]!) :
    left = right := by
  apply InteractionPaymentComplete.amounts_injective
  apply List.ext_getElem
  · simp [InteractionMana.amounts]
  · intro i hi hj
    have bound : i < 6 := by simpa [InteractionMana.amounts] using hi
    have equal := Nat.add_right_cancel ((a i bound).trans (b i bound).symm)
    simpa only [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] using equal

/-- The same announced payment and targets transport across source-tap choices.
Casting does not tap sources or put a creature directly onto the battlefield. -/
theorem cast {g h i payment targets ga hb} (e : Same g h)
    (a : ActivatedPriorityEffect.Cast g i payment targets ga)
    (b : ActivatedPriorityEffect.Cast h i payment targets hb) : Same ga hb := by
  obtain ⟨hand,stack,next,generic,coordinates,cards,spells,frame⟩ := a
  obtain ⟨hand',stack',next',generic',coordinates',cards',spells',frame'⟩ := b
  have hands : hand = hand' := by
    apply alloc.vec.Vec.ext
    rw [cards,cards',hand_same e]
  have stack_equal : stack = stack' := by
    apply alloc.vec.Vec.ext
    rw [spells,spells',e.stack,e.actor,hand_same e]
  have pools : next = next' := by
    apply remaining_unique (InteractionActivation.pool h) payment
    · intro j hj
      simpa only [pool_same e] using (coordinates j hj).2
    · exact fun j hj => (coordinates' j hj).2
  rw [frame,frame']
  refine {
    actor := e.actor,active := e.active,turn := e.turn,phase := e.phase,rng := e.rng,
    nextId := e.nextId,land := e.land,combat := e.combat,kept := e.kept,
    declarations := e.declarations,mulligans := e.mulligans,bottom := e.bottom,outcome := e.outcome,
    first_step := e.first_step,early := e.early,priority_point := e.priority_point,
    priority := by rw [e.priority],mana := by rw [e.mana,e.actor,pools],stack := stack_equal,triggers := e.triggers,
    life := ?_,hand := ?_,library := ?_,graveyard := ?_,boards := ?_,colors := ?_}
  all_goals
    intro player
    have life := e.life player
    have hand_eq := e.hand player
    have library := e.library player
    have grave := e.graveyard player
    have board := e.boards player
    have colors := e.colors player
    cases actor : g.actor <;> cases player <;>
      simp_all [TurnCleanup.seatAt,InteractionCleanup.seatAt,ManaGame.boardAt,DeploymentAPI.seat,
        OpeningRound.get,OpeningTransition.actorFin,TwoDeck.atPlayer,TwoDeck.player,
        OpeningTransition.actorIndex,Array.set_val_eq,← e.actor]

end ManaCastTransport
