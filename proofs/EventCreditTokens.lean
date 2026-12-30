import EventCapacity
import TokenObjects

open Aeneas Aeneas.Std mtg_engine
namespace EventCreditTokens
open TokenAllocation TokenObjects
noncomputable section

/-- Tokens have no latent event credit from their origin card. -/
theorem board_credit (g : Game) (origin : cards.Card) (definition : tokens.Definition)
    (player : Player) (amount : U16) (board : alloc.vec.Vec Permanent)
    (objects : board.val.map view = (seatAt g player).board.val.map view ++
      created g.next_id.val origin definition amount.val) :
    (board.val.map EventCapacity.board).sum =
      ((seatAt g player).board.val.map EventCapacity.board).sum := by
  have mapped := congrArg (fun objects => (objects.map (fun entry => EventCapacity.board entry.2)).sum) objects
  have viewCredit : (fun p => EventCapacity.board (view p).2) = EventCapacity.board := by
    funext p
    unfold view EventCapacity.board
    rfl
  have createdCredit : ((created g.next_id.val origin definition amount.val).map
      (fun entry => EventCapacity.board entry.2)).sum = 0 := by
    simp [created,List.map_map,Function.comp_def,EventCapacity.board,newborn]
  simpa only [List.map_append,List.sum_append,List.map_map,Function.comp_def,
    viewCredit,createdCredit,Nat.add_zero] using mapped

@[step] theorem allocates (g : Game) (origin : cards.Card)
    (definition : tokens.Definition) (player : Player) (amount : U16)
    (budget : EventCapacity.Budget g)
    (identities : g.next_id.val + amount.val ≤ 240)
    (space : (seatAt g player).board.length + amount.val ≤ Usize.max) :
    spells.Game.execute_instruction_loop1 g origin definition (.Fixed amount) player 0#u16
      ⦃ r => EventCapacity.Budget r ⦄ := by
  step with exact_objects g origin definition player amount identities space
    as ⟨after,board,next,result,advanced,objects⟩
  have retained := board_credit g origin definition player amount board objects
  rw [result]
  cases player <;>
    simp [EventCapacity.Budget,EventCapacity.remaining,EventCapacity.seat,
      updated,seatAt,seatIndex,Array.set_val_eq] at retained budget ⊢
  all_goals omega

#print axioms allocates
end
end EventCreditTokens
