import TokenCapacity
import TokenObjects

open Aeneas Aeneas.Std mtg_engine
namespace TokenCreditAllocation
open TokenAllocation TokenObjects
noncomputable section

/-- New token objects carry no latent card ability. Creating them consumes only
the reserved allocation credits, without creating new credits from origin IDs. -/
theorem board_credit (g : Game) (origin : cards.Card) (definition : tokens.Definition)
    (player : Player) (amount : U16) (board : alloc.vec.Vec Permanent)
    (objects : board.val.map view = (seatAt g player).board.val.map view ++
      created g.next_id.val origin definition amount.val) :
    (board.val.map TokenCapacity.board).sum =
      ((seatAt g player).board.val.map TokenCapacity.board).sum := by
  have mapped := congrArg (fun objects => (objects.map (fun entry => TokenCapacity.board entry.2)).sum) objects
  have viewCredit : (fun p => TokenCapacity.board (view p).2) = TokenCapacity.board := by
    funext p
    unfold view TokenCapacity.board
    rfl
  have createdCredit : ((created g.next_id.val origin definition amount.val).map
      (fun entry => TokenCapacity.board entry.2)).sum = 0 := by
    simp [created,List.map_map,Function.comp_def,TokenCapacity.board,newborn]
  simpa only [List.map_append,List.sum_append,List.map_map,Function.comp_def,
    viewCredit,createdCredit,Nat.add_zero] using mapped


@[step] theorem allocates (g : Game) (origin : cards.Card)
    (definition : tokens.Definition) (player : Player) (amount : U16) (fuel : Nat)
    (enough : amount.val ≤ fuel)
    (reserved : g.next_id.val + TokenCapacity.remaining g + fuel ≤ 240)
    (space : (seatAt g player).board.length + amount.val ≤ Usize.max) :
    spells.Game.execute_instruction_loop1 g origin definition (.Fixed amount) player 0#u16
      ⦃ r => r.next_id.val + TokenCapacity.remaining r + (fuel - amount.val) ≤ 240 ⦄ := by
  step with exact_objects g origin definition player amount (by omega) space
    as ⟨after,board,next,result,advanced,objects⟩
  have retained := board_credit g origin definition player amount board objects
  rw [result]
  cases player <;>
    simp [TokenCapacity.remaining,TokenCapacity.seat,updated,seatAt,seatIndex,
      Array.set_val_eq,advanced] at retained reserved ⊢
  all_goals omega

@[step] theorem instruction (g : Game) (spell : StackSpell)
    (definition : tokens.Definition) (amount : U16) (first second : Bool) (fuel : Nat)
    (enough : amount.val ≤ fuel)
    (reserved : g.next_id.val + TokenCapacity.remaining g + fuel ≤ 240)
    (space : (seatAt g spell.controller).board.length + amount.val ≤ Usize.max) :
    spells.Game.execute_instruction g spell
      (.CreateTokens .Controller definition (.Fixed amount)) first second
      ⦃ r => r.1 = false ∧
        r.2.next_id.val + TokenCapacity.remaining r.2 + (fuel - amount.val) ≤ 240 ⦄ := by
  simp only [spells.Game.execute_instruction,spells.PlayerBinding.resolve,bind_ok]
  step with allocates g spell.card definition spell.controller amount fuel enough reserved space
  simp_all

#print axioms board_credit
#print axioms allocates
#print axioms instruction
end
end TokenCreditAllocation
