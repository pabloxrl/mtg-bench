import SharedCleanupProgress
import SharedPriorityShape

open Aeneas Aeneas.Std mtg_engine
namespace SharedDiscardProgress
open OpeningTransition OpeningActions InteractionActivation InteractionInventory InteractionDiscard

def Changed (g r : Game) : Prop :=
  (SharedPriorityShape.Same g r ∧ (seat r).hand.length + 1 = (seat g).hand.length) ∨
    r.turn.val = g.turn.val + 1

theorem effect (g r : Game) (i : Usize) (hand graveyard : alloc.vec.Vec cards.Card)
    (inside : i.val < (seat g).hand.length)
    (removed : hand.val = (seat g).hand.val.eraseIdx i.val)
    (h : InteractionCleanup.Effect (discarded g hand graveyard) r) : Changed g r := by
  unfold InteractionCleanup.Effect at h
  split at h
  · rw [h]
    apply Or.inl
    refine ⟨rfl,?_⟩
    have count := congrArg List.length removed
    simp only [List.length_eraseIdx,if_pos inside] at count
    cases actor : g.actor <;>
      simp [discarded,seat,actorIndex,actor,Array.set_val_eq,alloc.vec.Vec.length] at count inside ⊢ <;> omega
  · obtain ⟨s0,s1,ready,turn,h0,h1,hr,ht,state⟩ := h
    rw [state]
    exact Or.inr ht

@[step] theorem discard (decks : Player → cards.Deck) (g : Game)
    (before : SharedTurnCore.Core decks g) (flow : ActivatedFlow.Valid g) (live : g.outcome = none)
    (phase : g.phase = .Cleanup) (point : g.priority_point = none) (positive : 1 ≤ g.turn.val)
    (pending : g.triggers.pending.val = [])
    (empty : g.stack.val = [])
    (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0)
    (i : Usize) (hi : i.val < (InteractionActivation.seat g).hand.length) :
    Game.apply g g.actor (.Discard i) ⦃ r => r.1 = .Ok () ∧ Changed g r.2 ⦄ := by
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
  have converted : InteractionCleanup.Effect (discarded g hand graveyard) r.2 := by
    simpa only [TurnAPI.discarded,discarded,seats] using effect
  exact ⟨ok,SharedDiscardProgress.effect g r.2 i hand graveyard hi (by simpa only [seats] using hh) converted⟩


#print axioms effect
#print axioms discard
end SharedDiscardProgress
