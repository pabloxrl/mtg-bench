import CounterCapacity
import TokenObjects

open Aeneas Aeneas.Std mtg_engine
namespace CounterCreditTokens
open TokenAllocation TokenObjects
noncomputable section

/-- Tokens start at zero counters and have no latent origin-card ability. -/
theorem board_credit (g : Game) (origin : cards.Card) (definition : tokens.Definition)
    (player : Player) (amount : U16) (board : alloc.vec.Vec Permanent)
    (objects : board.val.map view = (seatAt g player).board.val.map view ++
      created g.next_id.val origin definition amount.val) :
    (board.val.map CounterCapacity.board).sum =
      ((seatAt g player).board.val.map CounterCapacity.board).sum ∧
    (board.val.map (fun p => p.plus_one_counters.val)).sum =
      ((seatAt g player).board.val.map (fun p => p.plus_one_counters.val)).sum := by
  constructor
  · have mapped := congrArg (fun objects => (objects.map (fun entry => CounterCapacity.board entry.2)).sum) objects
    have viewCredit : (fun p => CounterCapacity.board (view p).2) = CounterCapacity.board := by
      funext p
      unfold view CounterCapacity.board
      rfl
    have createdCredit : ((created g.next_id.val origin definition amount.val).map
        (fun entry => CounterCapacity.board entry.2)).sum = 0 := by
      simp [created,List.map_map,Function.comp_def,CounterCapacity.board,newborn]
    simpa only [List.map_append,List.sum_append,List.map_map,Function.comp_def,
      viewCredit,createdCredit,Nat.add_zero] using mapped
  · have mapped := congrArg (fun objects => (objects.map (fun entry => entry.2.plus_one_counters.val)).sum) objects
    simpa [List.map_append,List.sum_append,List.map_map,Function.comp_def,view,created,newborn] using mapped

@[step] theorem allocates (g : Game) (origin : cards.Card)
    (definition : tokens.Definition) (player : Player) (amount : U16)
    (budget : CounterCapacity.Budget g)
    (identities : g.next_id.val + amount.val ≤ 240)
    (space : (seatAt g player).board.length + amount.val ≤ Usize.max) :
    spells.Game.execute_instruction_loop1 g origin definition (.Fixed amount) player 0#u16
      ⦃ r => CounterCapacity.Budget r ⦄ := by
  step with exact_objects g origin definition player amount identities space
    as ⟨after,board,next,result,advanced,objects⟩
  have retained := board_credit g origin definition player amount board objects
  rw [result]
  cases player <;>
    simp [CounterCapacity.Budget,CounterCapacity.used,CounterCapacity.remaining,CounterCapacity.seat,
      updated,seatAt,seatIndex,Array.set_val_eq] at retained budget ⊢
  all_goals omega

#print axioms allocates
end
end CounterCreditTokens
