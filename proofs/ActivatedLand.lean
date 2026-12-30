import DeploymentPlain
import ActivatedCasting
import ActivatedMenuMembership

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedLand
open OpeningTransition OpeningActions InteractionActivation ActivatedInventory
open InteractionInventory (seatCards move_to_tail)

theorem inventory (decks : Player → cards.Deck) (g r : Game) (i : Usize)
    (conserved : ActivatedInventory.Conserved decks g) (hi : i.val < (seat g).hand.length)
    (effect : DeploymentAPI.Effect g i true [] r) : ActivatedInventory.Conserved decks r := by
  obtain ⟨_,_,hand,board,next,cards,objects,nextId,rfl⟩ := effect
  simp only [← DeploymentAPI.activation_seat] at cards objects ⊢
  rw [getElem!_pos (seat g).hand.val i.val hi] at objects
  intro player
  have moved := (move_to_tail (seat g).hand.val
    ((seat g).library.val ++ (seat g).graveyard.val ++ (seat g).board.val.map Permanent.card)
    i.val hi).append_right (stackCards g.stack.val g.actor)
  have here : (ActivatedInventory.inventory {g with
      seats := g.seats.set (actorIndex g.actor) {seat g with hand,board},
      next_id := next,land_played := true,priority := {g.priority with passed := false}} player).Perm
      (ActivatedInventory.inventory g player) := by
    cases actor : g.actor <;> cases player
    all_goals
      simp [ActivatedInventory.inventory,seatCards,cards,objects,DeploymentAPI.entry,
        actor,actorIndex,seat,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,
        List.append_assoc,getElem!_pos (seat g).hand.val i.val hi] at moved ⊢
    all_goals exact moved
  exact here.trans (conserved player)

theorem potential (g r : Game) (i : Usize) (budget : ActivatedPotential.Budget g)
    (hi : i.val < (seat g).hand.length) (effect : DeploymentAPI.Effect g i true [] r) :
    ActivatedPotential.Budget r := by
  obtain ⟨_,_,hand,board,next,cards,objects,nextId,rfl⟩ := effect
  simp only [← DeploymentAPI.activation_seat] at cards objects ⊢
  have count := congrArg List.length cards
  simp only [List.length_eraseIdx] at count
  have index : i.val < (seat g).hand.val.length := hi
  rw [if_pos index] at count
  cases actor : g.actor <;>
    simp [ActivatedPotential.Budget,ActivatedPotential.potential,ActivatedPotential.unspent,
      actorIndex,seat,OpeningRound.get,actorFin,actor,Array.set_val_eq,
      alloc.vec.Vec.length,objects,DeploymentAPI.entry,ActivatedPotential.credit] at budget count index ⊢
  all_goals omega

theorem fresh_hand (decks : Player → cards.Deck) (g : Game)
    (inventory : ActivatedInventory.Conserved decks g)
    (budget : InteractionObjectBudget.Budget g) (hi : 0 < (seat g).hand.length) : g.next_id.val < 80 := by
  have one := ActivatedInventory.seat_total decks g inventory .One
  have two := ActivatedInventory.seat_total decks g inventory .Two
  cases actor : g.actor <;>
    simp [TwoDeck.atPlayer,TwoDeck.player,InteractionObjectBudget.Budget,
      InteractionObjectBudget.used,seat,actorIndex,actor] at one two budget hi
  all_goals omega

theorem preserves (decks : Player → cards.Deck) (g r : Game) (i : Usize)
    (domain : ActivatedInvariant.Domain decks g) (hi : i.val < (seat g).hand.length)
    (effect : DeploymentAPI.Effect g i true [] r) : ActivatedInvariant.Domain decks r := by
  have plain := DeploymentPlain.land domain.plain effect
  have cards := inventory decks g r i domain.structural.inventory hi effect
  have budget := potential g r i domain.potential hi effect
  obtain ⟨_,_,hand,board,next,remaining,objects,nextId,rfl⟩ := effect
  simp only [← DeploymentAPI.activation_seat] at remaining objects ⊢
  refine ⟨⟨cards,?_,?_,domain.structural.payload,?_,domain.structural.triggers_empty,domain.structural.legacy⟩,?_,budget,?_,plain⟩
  · apply InteractionIdentity.allocated g _ domain.structural.identities _ nextId
    have appended := InteractionIdentity.appended g g.actor board
      (seat g).hand.val[i.val]! next (by simpa [DeploymentAPI.entry,InteractionInventory.actor_seat] using objects)
    cases actor : g.actor <;>
      simpa [InteractionIdentity.ids,actorIndex,seat,TwoDeck.atPlayer,TwoDeck.player,actor,Array.set_val_eq] using appended
  · have old := domain.structural.allocation
    have count := congrArg List.length objects
    simp only [List.length_append,List.length_cons,List.length_nil] at count
    cases actor : g.actor <;>
      simp [InteractionObjectBudget.Budget,InteractionObjectBudget.used,actorIndex,seat,
        actor,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,alloc.vec.Vec.length] at old count ⊢
    all_goals omega
  · exact ⟨domain.structural.protocol.active,domain.structural.protocol.owner⟩
  · have here : ∀ p ∈ (seat g).board.val, ActivatedBoardFrames.Bounds p := by
      cases actor : g.actor <;> simpa [seat,actorIndex,actorFin,actor] using domain.bounds (actorFin g.actor)
    have new : ∀ p ∈ board.val, ActivatedBoardFrames.Bounds p := by
      intro p hp
      rw [objects] at hp
      rcases List.mem_append.mp hp with old | new
      · exact here p old
      · simp only [List.mem_singleton] at new
        rw [new]
        simp [ActivatedBoardFrames.Bounds,SpellTemporaryBounds.Stats,DeploymentAPI.entry,
          spells.Temporary.NONE]
    intro j
    fin_cases j <;> cases actor : g.actor <;> simp [actorIndex,seat,actor,Array.set_val_eq]
    all_goals first | exact new | exact domain.bounds 0 | exact domain.bounds 1
  · have added := SpellResourceAllocation.allocated g g.actor {seat g with hand,board}
      (DeploymentAPI.entry g (seat g).hand.val[i.val]!) domain.resource
      (by simp only [InteractionInventory.actor_seat])
      (by simpa only [InteractionInventory.actor_seat] using objects) rfl
    exact SpellResourceAllocation.seats_eq _ _ added rfl

@[step] theorem plays (decks : Player → cards.Deck) (g : Game) (i : Usize)
    (domain : ActivatedInvariant.Domain decks g) (live : g.outcome = none)
    (phase : g.phase = .Main1 ∨ g.phase = .Main2) (point : g.priority_point = none)
    (member : Action.PlayLand i ∈ SpellLegalMenu.menu g) :
    Game.apply g g.actor (.PlayLand i) ⦃ r => r.1 = .Ok () ∧ ActivatedInvariant.Domain decks r.2 ∧ ActivatedResourceFrames.Frame g r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := Or.inr phase
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.structural.inventory domain.structural.identities domain.structural.legacy domain.structural.triggers_empty live priority)
  have offered : Action.PlayLand i ∈ actions.val := by simpa only [order] using member
  have count := ActivatedInventory.seat_total decks g domain.structural.inventory g.actor
  rw [InteractionInventory.actor_seat] at count
  obtain ⟨timing,unused,card,selected,land⟩ := SpellLandSelection.selected g i (by omega)
    (by simpa [SpellLegalMenu.menu,point] using member)
  have hi : i.val < (seat g).hand.length := (List.getElem?_eq_some_iff.mp selected).1
  have fresh := fresh_hand decks g domain.structural.inventory domain.structural.allocation (by omega)
  apply WP.spec_mono (InteractionLand.plays g i actions live (domain.structural.protocol.owner priority)
    actual offered (by omega) hi (by omega) (by omega))
  intro r result
  obtain ⟨ok,hand,board,next,cards,objects,nextId,state⟩ := result
  have effect : DeploymentAPI.Effect g i true [] r.2 := by
    refine ⟨rfl,rfl,hand,board,next,?_,?_,nextId,?_⟩
    · simpa only [← DeploymentAPI.activation_seat] using cards
    · simpa only [← DeploymentAPI.activation_seat,DeploymentAPI.entry,getElem!_pos (seat g).hand.val i.val hi] using objects
    · simpa only [← DeploymentAPI.activation_seat] using state
  refine ⟨ok,preserves decks g r.2 i domain hi effect,?_⟩
  rw [state]
  refine ⟨rfl,rfl,rfl,?_,rfl,?_,?_,rfl,rfl,rfl⟩
  · intro j
    fin_cases j <;> cases actor : g.actor <;> simp [seat,actorIndex,actor,Array.set_val_eq]
  · intro j
    fin_cases j <;> cases actor : g.actor <;>
      simp [seat,actorIndex,actor,Array.set_val_eq,objects,List.map_append]
    all_goals exact List.sublist_append_left _ _
  · intro j
    fin_cases j <;> cases actor : g.actor <;> simp [seat,actorIndex,actor,Array.set_val_eq]

#print axioms plays
#print axioms preserves
#print axioms inventory
#print axioms potential
#print axioms fresh_hand
end ActivatedLand
