import ActivatedInvariant
import DeploymentAPI

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedCasting
open OpeningTransition OpeningActions InteractionActivation ActivatedInventory
open InteractionInventory (seatCards move_to_tail)

theorem cast_inventory (g : Game) (hand : Usize) (targets : Targets)
    (hi : hand.val < (InteractionActivation.seat g).hand.length)
    (remaining : alloc.vec.Vec cards.Card) (stack : alloc.vec.Vec StackSpell)
    (hremaining : remaining.val = (InteractionActivation.seat g).hand.val.eraseIdx hand.val)
    (hstack : stack.val = g.stack.val ++ [{ability := none, card := (InteractionActivation.seat g).hand.val[hand.val]'hi, controller := g.actor, targets := targets}])
    (next : interaction.ManaPool) (p : Player) :
    (inventory {g with seats := g.seats.set (actorIndex g.actor) {InteractionActivation.seat g with hand := remaining}, mana := g.mana.set (actorIndex g.actor) next, stack := stack, priority := {g.priority with passed := false}} p).Perm
      (inventory g p) := by
  have moved := move_to_tail (InteractionActivation.seat g).hand.val
    ((InteractionActivation.seat g).library.val ++ (InteractionActivation.seat g).graveyard.val ++
      (InteractionActivation.seat g).board.val.map Permanent.card ++ stackCards g.stack.val g.actor) hand.val hi
  cases ha : g.actor <;> cases hp : p
  all_goals
    simp [inventory, seatCards, stackCards, hstack, hremaining, ha, hp,
      actorIndex, InteractionActivation.seat, TwoDeck.atPlayer, TwoDeck.player,
      Array.set_val_eq, List.append_assoc] at moved ⊢
  all_goals exact moved

theorem inventory (decks : Player → cards.Deck) (g r : Game) (i : Usize)
    (payment : interaction.ManaPool) (targets : Targets)
    (conserved : ActivatedInventory.Conserved decks g)
    (hi : i.val < (seat g).hand.length) (effect : DeploymentAPI.CastEffect g i payment targets r) :
    ActivatedInventory.Conserved decks r := by
  obtain ⟨hand,stack,next,paid,cards,spells,rfl⟩ := effect
  simp only [← DeploymentAPI.activation_seat] at cards spells ⊢
  have actual : stack.val = g.stack.val ++
      [{ability := none,card := (seat g).hand.val[i.val]'hi,controller := g.actor,targets}] := by
    simpa only [getElem!_pos (seat g).hand.val i.val hi] using spells
  intro player
  exact (cast_inventory g i targets hi hand stack cards actual next player).trans (conserved player)

theorem potential (g r : Game) (i : Usize) (payment : interaction.ManaPool) (targets : Targets)
    (budget : ActivatedPotential.Budget g) (hi : i.val < (seat g).hand.length)
    (effect : DeploymentAPI.CastEffect g i payment targets r) : ActivatedPotential.Budget r := by
  obtain ⟨hand,stack,next,paid,cards,spells,rfl⟩ := effect
  simp only [← DeploymentAPI.activation_seat] at cards spells ⊢
  have spent := ActivatedPotential.payment_total (pool g) payment next _ paid
  have count := congrArg List.length cards
  have stacked := congrArg List.length spells
  simp only [List.length_eraseIdx,List.length_append,List.length_cons,List.length_nil] at count stacked
  have index : i.val < (seat g).hand.val.length := hi
  rw [if_pos index] at count
  cases actor : g.actor <;>
    simp [ActivatedPotential.Budget,ActivatedPotential.potential,ActivatedPotential.unspent,
      actorIndex,seat,OpeningRound.get,actorFin,actor,Array.set_val_eq,
      pool,TwoDeck.atPlayer,TwoDeck.player,alloc.vec.Vec.length] at budget count spent index ⊢
  all_goals omega

theorem preserves (decks : Player → cards.Deck) (g r : Game) (i : Usize)
    (payment : interaction.ManaPool) (targets : Targets)
    (domain : ActivatedInvariant.Domain decks g) (hi : i.val < (seat g).hand.length)
    (effect : DeploymentAPI.CastEffect g i payment targets r) : ActivatedInvariant.Domain decks r := by
  have cards := inventory decks g r i payment targets domain.structural.inventory hi effect
  have budget := potential g r i payment targets domain.potential hi effect
  obtain ⟨hand,stack,next,paid,remaining,stacked,rfl⟩ := effect
  refine ⟨⟨cards,?_,?_,?_,?_,domain.structural.triggers_empty,domain.structural.legacy⟩,?_,budget,?_,?_⟩
  · have ids : InteractionIdentity.ids {g with
        seats := g.seats.set (actorIndex g.actor) {DeploymentAPI.seat g with hand},
        mana := g.mana.set (actorIndex g.actor) next, stack,
        priority := {g.priority with passed := false}} = InteractionIdentity.ids g := by
      cases actor : g.actor <;> simp [InteractionIdentity.ids,DeploymentAPI.seat,OpeningRound.get,actorFin,actorIndex,actor,Array.set_val_eq]
    exact ⟨by simpa only [ids] using domain.structural.identities.below,
      by simpa only [ids] using domain.structural.identities.unique⟩
  · cases actor : g.actor <;>
      simpa [InteractionObjectBudget.Budget,InteractionObjectBudget.used,DeploymentAPI.seat,
        OpeningRound.get,actorFin,actorIndex,actor,Array.set_val_eq] using domain.structural.allocation
  · intro entry member source program payload
    rw [stacked] at member
    simp only [List.mem_append,List.mem_singleton] at member
    rcases member with old | rfl
    · exact domain.structural.payload entry old source program payload
    · simp at payload
  · exact ⟨domain.structural.protocol.active,domain.structural.protocol.owner⟩
  · intro j
    fin_cases j <;> cases actor : g.actor <;>
      simp [DeploymentAPI.seat,OpeningRound.get,actorFin,actorIndex,actor,Array.set_val_eq]
    all_goals first | exact domain.bounds 0 | exact domain.bounds 1
  · apply SpellResourceAllocation.statistics_eq g _ domain.resource
    · cases actor : g.actor <;> simp [SpellResource.objects,DeploymentAPI.seat,OpeningRound.get,actorFin,actorIndex,actor,Array.set_val_eq]
    · cases actor : g.actor <;> simp [SpellResource.graveCredit,DeploymentAPI.seat,OpeningRound.get,actorFin,actorIndex,actor,Array.set_val_eq]
  · constructor <;> intro j
    all_goals fin_cases j <;> cases actor : g.actor <;>
      simp [SpellPhysical.Physical,SpellCounterBound.Bounded,LegacyPlain.Plain,
        DeploymentAPI.seat,OpeningRound.get,actorFin,actorIndex,actor,Array.set_val_eq]
    all_goals first | simpa using domain.plain.1 0 | simpa using domain.plain.1 1 | simpa using domain.plain.2 0 | simpa using domain.plain.2 1

#print axioms preserves
#print axioms cast_inventory
#print axioms inventory
#print axioms potential
end ActivatedCasting
