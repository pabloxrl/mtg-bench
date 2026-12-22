import ManaSourceChoices
import ManaOrderSourceTransport

open Aeneas Aeneas.Std mtg_engine
namespace ManaOrderSourceChoices
open ManaOrder ManaSourceChoices

/-- The selected witness is both an actual offered action and a matching-color
    source. The initialized domains supply identity uniqueness. -/
theorem corresponding {decks decks' g h id r actions} (same : State g h)
    (domain : ActivatedInvariant.Domain decks g) (domain' : ActivatedInvariant.Domain decks' h)
    (live : h.outcome = none) (priority : InteractionInvariant.HasPriority h)
    (menu : InterfaceMenu.Menu h actions) (effect : InteractionManaInvariant.Effect g id r) :
    ∃ other, Action.ActivateMana other ∈ actions ∧ ManaSourceTransport.SourceMatch g id h other := by
  obtain ⟨index,p,next,lookup,identity,available,amounts,frame⟩ := effect
  have colors : ManaColorOrder.Covers (InteractionActivation.seat g).board.val
      (InteractionActivation.seat h).board.val := by
    have colors := same.colors g.actor
    have actor := same.actor
    cases ga : g.actor <;> cases hb : h.actor <;>
      simp_all [ManaGame.boardAt,TurnCleanup.seatAt,InteractionCleanup.seatAt,
        InteractionActivation.seat,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player]
  obtain ⟨q,member,available',color,raw⟩ := ManaColorOrder.corresponding colors (List.mem_of_getElem? lookup) available
  have actual : Action.ActivateMana q.id ∈ actions := by
    apply offered live priority menu
    simpa only [pool_same same] using raw
  have matched := matching domain domain' p q (List.mem_of_getElem? lookup) member color.symm
  exact ⟨q.id,actual,by simpa only [identity] using matched⟩

end ManaOrderSourceChoices
