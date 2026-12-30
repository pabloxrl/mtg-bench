import SharedSafeState
import ActivatedDiagnosticWindows
import SharedDiscardTransfer
import SharedDiscardAPI
import SharedCleanupPriority

open Aeneas Aeneas.Std mtg_engine
namespace SharedSafeDiscard
open OpeningTransition OpeningActions InteractionActivation InteractionInventory InteractionDiscard

@[step] theorem applies (decks : Player → cards.Deck) (g : Game)
    (before : SharedTurnCore.Core decks g) (health : ActivatedDiagnosticBounds.Valid g) (live : g.outcome = none)
    (phase : g.phase = .Cleanup) (point : g.priority_point = none) (positive : 1 ≤ g.turn.val)
    (pending : g.triggers.pending.val = [])
    (empty : g.stack.val = [])
    (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0)
    (i : Usize) (hi : i.val < (InteractionActivation.seat g).hand.length) :
    Game.apply g g.actor (.Discard i) ⦃ r => r.1 = .Ok () ∧ SharedSafeState.Valid decks r.2 ⦄ := by
  have bounds := SharedObjectBounds.boards g before.resources.1 before.resources.2.1
  have boards : ∀ p, (TurnCleanup.seatAt g p).board.length ≤ 240 := by
    intro p
    cases p
    · exact bounds 0
    · exact bounds 1
  have hands : ∀ p, (TurnCleanup.seatAt g p).hand.length ≤ 40 := by
    intro p
    have total := SharedInventory.total decks g before.inventory p
    simp only [SharedInventory.inventory,SpellDestroy.seatInventory,List.length_append] at total
    change (TwoDeck.atPlayer g.seats (TwoDeck.player p)).hand.val.length ≤ 40
    omega
  have libraries : ∀ p, (TurnCleanup.seatAt g p).library.length ≤ 40 := by
    intro p
    have total := SharedInventory.total decks g before.inventory p
    simp only [SharedInventory.inventory,SpellDestroy.seatInventory,List.length_append] at total
    change (TwoDeck.atPlayer g.seats (TwoDeck.player p)).library.val.length ≤ 40
    omega
  have grave : (DeploymentAPI.seat g).graveyard.length ≤ 40 := by
    have total := SharedInventory.total decks g before.inventory g.actor
    simp only [SharedInventory.inventory,SpellDestroy.seatInventory,List.length_append] at total
    cases actor : g.actor <;>
      simp [DeploymentAPI.seat,OpeningRound.get,actorFin,actorIndex,TwoDeck.atPlayer,TwoDeck.player,actor,alloc.vec.Vec.length] at total ⊢ <;> omega
  have selected : i.val < (DeploymentAPI.seat g).hand.length := by
    cases actor : g.actor <;>
      simpa [DeploymentAPI.seat,InteractionActivation.seat,OpeningRound.get,actorFin,actorIndex,actor] using hi
  apply WP.spec_mono (SharedDiscardAPI.discard g phase point live boards hands libraries grave
    (ActivatedDrawClock.turn_bound g before.drawClock live) pending i selected)
  rintro r ⟨ok,hand,graveyard,hh,hg,effect⟩
  have seats : DeploymentAPI.seat g = InteractionActivation.seat g := by
    cases actor : g.actor <;> simp [DeploymentAPI.seat,InteractionActivation.seat,OpeningRound.get,actorFin,actorIndex,actor]
  rw [seats] at hh hg
  have after := SharedDiscardTransfer.moved decks g before live empty mana i hi hand graveyard hh hg
  have converted : InteractionCleanup.Effect (discarded g hand graveyard) r.2 := by
    simpa only [TurnAPI.discarded,discarded,seats] using effect
  have post := SharedCleanupPriority.preserves decks _ r.2 after.toPriority after.typed after.drawClock live
    phase point positive empty pending mana converted
  have transferred : ActivatedDiagnosticBounds.Valid (discarded g hand graveyard) := by
    apply ActivatedDiagnosticBounds.frame g (discarded g hand graveyard) health rfl
    intro j
    fin_cases j <;> cases actor : g.actor <;>
      simp [discarded,actorIndex,InteractionActivation.seat,actor,Array.set_val_eq]
  exact ⟨ok,post.1.toSpending,ActivatedDiagnosticBounds.cleanup _ r.2 transferred
    (ActivatedDrawClock.turn_bound g before.drawClock live) converted⟩


#print axioms applies
end SharedSafeDiscard
