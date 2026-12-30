import CounterCapacity
import CounterInstruction

open Aeneas Aeneas.Std mtg_engine
namespace CounterCreditInstruction
noncomputable section

/-- Counter updates retain the latent program attached to every physical
object; they cannot manufacture another trigger or its reserved credits. -/
theorem board_credit (before after : alloc.vec.Vec Permanent) (amount : U16) (id : U8)
    (effect : CounterScan.BoardResult before after amount id) :
    (after.val.map CounterCapacity.board).sum = (before.val.map CounterCapacity.board).sum := by
  have mapped := congrArg (fun xs : List (Permanent × Nat) =>
    (xs.map (fun entry => CounterCapacity.board entry.1)).sum) effect
  simp [CounterScan.BoardResult,List.map_map,Function.comp_def,CounterScan.view,
    CounterScan.changed,CounterCapacity.board,apply_ite] at mapped
  exact mapped

/-- Unique object identities make a targeted addition affect at most one
permanent across both seats. -/
theorem selected_once (left right : List Permanent) (id : U8)
    (unique : ((left ++ right).map Permanent.id).Nodup) :
    left.countP (fun p => p.id == id) + right.countP (fun p => p.id == id) ≤ 1 := by
  have h := List.nodup_iff_count_le_one.mp unique id
  simpa [List.count,List.countP_map,List.countP_append,Function.comp_def,BEq.comm] using h

/-- Exact execution consumes only the reserved counter additions. Duplicated
identities are excluded explicitly, rather than silently bounding their cost. -/
theorem consumes (g after : Game) (amount : U16) (id : U8) (fuel : Nat)
    (effect : CounterInstruction.ModifiedGame g after amount id)
    (unique : ((g.seats.val[0].board.val ++ g.seats.val[1].board.val).map Permanent.id).Nodup)
    (enough : amount.val ≤ fuel)
    (reserved : CounterCapacity.used g + CounterCapacity.remaining g + fuel ≤ 320) :
    CounterCapacity.used after + CounterCapacity.remaining after + (fuel - amount.val) ≤ 320 := by
  obtain ⟨b0,b1,h0,h1,rfl⟩ := effect
  have s0 := CounterInstruction.board_sum _ _ amount id h0
  have s1 := CounterInstruction.board_sum _ _ amount id h1
  have c0 := board_credit _ _ amount id h0
  have c1 := board_credit _ _ amount id h1
  have one := selected_once g.seats.val[0].board.val g.seats.val[1].board.val id unique
  have growth : amount.val * g.seats.val[0].board.val.countP (fun p => p.id == id) +
      amount.val * g.seats.val[1].board.val.countP (fun p => p.id == id) ≤ amount.val := by
    rw [← Nat.mul_add]
    exact (Nat.mul_le_mul_left amount.val one).trans_eq (Nat.mul_one _)
  simp [CounterCapacity.used,CounterCapacity.remaining,CounterCapacity.seat,
    CounterScan.withBoard,CounterEffect.seatAt,Array.set_val_eq,s0,s1,c0,c1] at reserved ⊢
  omega

@[step] theorem instruction (g : Game) (spell : StackSpell) (slot : spells.TargetSlot)
    (amount : U16) (first second : Bool) (id : U8) (fuel : Nat)
    (valid : (match slot with | .First => first | .Second => second) = true)
    (target : CounterInstruction.selectedTarget slot spell.targets = some (.Creature id))
    (safe : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.id = id → CounterScan.Safe amount p)
    (unique : ((g.seats.val[0].board.val ++ g.seats.val[1].board.val).map Permanent.id).Nodup)
    (enough : amount.val ≤ fuel)
    (reserved : CounterCapacity.used g + CounterCapacity.remaining g + fuel ≤ 320) :
    spells.Game.execute_instruction g spell (.AddCounters slot (.Fixed amount)) first second
      ⦃ r => r.1 = false ∧
        CounterCapacity.used r.2 + CounterCapacity.remaining r.2 + (fuel - amount.val) ≤ 320 ⦄ := by
  step with CounterInstruction.instruction g spell slot amount first second id valid target safe
    as ⟨after,failed,effect⟩
  exact ⟨failed,consumes g after.2 amount id fuel effect unique enough reserved⟩

#print axioms consumes
#print axioms instruction
end
end CounterCreditInstruction
