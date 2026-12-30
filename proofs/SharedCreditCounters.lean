import SharedCreditsUnchanged
import CounterCreditInstruction

open Aeneas Aeneas.Std mtg_engine
namespace SharedCreditCounters
noncomputable section

/-- Counter additions preserve allocation credits; they change neither origin
handles nor token status nor pending captured programs. -/
theorem board_credit (before after : alloc.vec.Vec Permanent) (amount : U16) (id : U8)
    (effect : CounterScan.BoardResult before after amount id) :
    (after.val.map TokenCapacity.board).sum = (before.val.map TokenCapacity.board).sum := by
  have mapped := congrArg (fun xs : List (Permanent × Nat) =>
    (xs.map (fun entry => TokenCapacity.board entry.1)).sum) effect
  simp [List.map_map,Function.comp_def,CounterScan.view,
    CounterScan.changed,TokenCapacity.board,apply_ite] at mapped
  exact mapped

theorem allocation (g after : Game) (amount : U16) (id : U8)
    (effect : CounterInstruction.ModifiedGame g after amount id) :
    TokenCapacity.remaining after = TokenCapacity.remaining g ∧ after.next_id = g.next_id := by
  obtain ⟨b0,b1,h0,h1,rfl⟩ := effect
  have zero := board_credit _ _ amount id h0
  have one := board_credit _ _ amount id h1
  constructor
  · simp [TokenCapacity.remaining,TokenCapacity.seat,CounterScan.withBoard,CounterEffect.seatAt,
      Array.set_val_eq,zero,one]
  · rfl

#print axioms allocation
end
end SharedCreditCounters
