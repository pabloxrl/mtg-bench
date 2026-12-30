import SharedZoneTransfer
import ActivatedDiscard
import SharedTurnCore

open Aeneas Aeneas.Std mtg_engine
namespace SharedDiscardTransfer
open OpeningTransition OpeningActions InteractionActivation InteractionInventory InteractionDiscard

theorem transfer (g : Game) (i : Usize) (hi : i.val < (InteractionActivation.seat g).hand.length)
    (hand graveyard : alloc.vec.Vec cards.Card)
    (hh : hand.val = (InteractionActivation.seat g).hand.val.eraseIdx i.val)
    (hg : graveyard.val = (InteractionActivation.seat g).graveyard.val ++ [(InteractionActivation.seat g).hand.val[i.val]!])
    (p : Player) : (SharedInventory.inventory (discarded g hand graveyard) p).Perm (SharedInventory.inventory g p) := by
  have hg' : graveyard.val = (InteractionActivation.seat g).graveyard.val ++ [(InteractionActivation.seat g).hand.val[i.val]'hi] := by
    have index : i.val < (InteractionActivation.seat g).hand.val.length := hi
    simpa only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem index,Option.getD_some] using hg
  have move := (move_to_tail (InteractionActivation.seat g).hand.val ((InteractionActivation.seat g).library.val ++ (InteractionActivation.seat g).graveyard.val) i.val hi).append_right
    (((InteractionActivation.seat g).board.val.filter (fun p => p.token.isNone)).map Permanent.card ++ ActivatedInventory.stackCards g.stack.val g.actor)
  cases ha : g.actor <;> cases p
  all_goals simp [SharedInventory.inventory, SpellDestroy.seatInventory, discarded, hh, hg', InteractionActivation.seat, actorIndex, ha,
    TwoDeck.atPlayer, TwoDeck.player, Array.set_val_eq, List.append_assoc,
    List.getElem?_eq_getElem hi] at move ⊢
  all_goals exact move


theorem frame (g : Game) (i : Usize) (hi : i.val < (seat g).hand.length)
    (hand graveyard : alloc.vec.Vec cards.Card)
    (hh : hand.val = (seat g).hand.val.eraseIdx i.val)
    (hg : graveyard.val = (seat g).graveyard.val ++ [(seat g).hand.val[i.val]!]) :
    SharedZoneTransfer.Frame g (discarded g hand graveyard) := by
  refine ⟨?_,?_,?_,?_,rfl,rfl,rfl⟩
  · intro player
    have he := transfer g i hi hand graveyard hh hg player
    have same := he
    exact (List.perm_append_right_iff (ActivatedInventory.stackCards g.stack.val player)).mp
      (by simpa only [SharedInventory.inventory,discarded] using same)
  · intro weight j
    have moved := ((List.getElem_cons_eraseIdx_perm hi).map weight).sum_eq
    simp only [List.map_cons,List.sum_cons] at moved
    fin_cases j <;> cases actor : g.actor <;>
      simp [discarded,InteractionActivation.seat,actorIndex,actor,Array.set_val_eq,hh] at moved ⊢
    all_goals omega
  · intro j
    fin_cases j <;> cases actor : g.actor <;>
      simp [discarded,InteractionActivation.seat,actorIndex,actor,Array.set_val_eq]
  · cases actor : g.actor <;>
      simp [discarded,InteractionActivation.seat,actorIndex,actor,Array.set_val_eq,
        SpellResource.graveCredit,SpellResource.credits,hg] <;> omega

theorem moved (decks : Player → cards.Deck) (g : Game)
    (before : SharedTurnCore.Core decks g) (live : g.outcome = none)
    (empty : g.stack.val = [])
    (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0)
    (i : Usize) (hi : i.val < (seat g).hand.length)
    (hand graveyard : alloc.vec.Vec cards.Card)
    (hh : hand.val = (seat g).hand.val.eraseIdx i.val)
    (hg : graveyard.val = (seat g).graveyard.val ++ [(seat g).hand.val[i.val]!]) :
    SharedTurnCore.Core decks (discarded g hand graveyard) := by
  let r := discarded g hand graveyard
  have zones := frame g i hi hand graveyard hh hg
  have core := SharedZoneTransfer.preserves decks g r before.toExact zones
  have budget := SharedPotential.reset decks r core.inventory core.resources.1 empty mana
  have declaration : SharedDeclarationFrame.Frame g r := by
    refine ⟨⟨rfl,?_⟩,?_,?_⟩
    · intro j
      fin_cases j <;> cases actor : g.actor <;>
        simp [r,discarded,InteractionActivation.seat,actorIndex,actor,Array.set_val_eq]
    · intro j
      fin_cases j <;> cases actor : g.actor <;>
        simp [r,discarded,InteractionActivation.seat,actorIndex,actor,Array.set_val_eq]
    · intro types j p member
      have same : r.seats.val[j.val].board = g.seats.val[j.val].board := zones.boards j
      exact types j p (same ▸ member)
  exact SharedTurnCore.retained decks g r before live ⟨core,budget⟩
    ⟨before.protocol.active,before.protocol.pending,before.protocol.triggerActor,before.protocol.ordinary⟩ declaration

#print axioms transfer
#print axioms frame
#print axioms moved
end SharedDiscardTransfer
