import TokenAllocation
import TokenInventory
open Aeneas Aeneas.Std mtg_engine
namespace TokenCreation
open TokenAllocation

theorem seat_updated (g : Game) (player : Player) (board : alloc.vec.Vec Permanent) (next : U8) :
    seatAt {g with
      next_id := next,
      seats := g.seats.set (seatIndex player) {seatAt g player with board := board}} player =
      {seatAt g player with board := board} := by
  cases player <;> simp [seatAt, seatIndex, Array.set_val_eq]

/-- The entire extracted creation loop terminates and consumes exactly the
requested identity/board capacity. Physical inventory is unchanged. The caller
must establish available capacity from initialized finite composition fuel. -/
@[step] theorem allocates (g : Game) (origin : cards.Card)
    (definition : tokens.Definition) (player : Player) (amount : U16)
    (ids : g.next_id.val + amount.val ≤ 240)
    (space : (seatAt g player).board.length + amount.val ≤ Usize.max) :
    spells.Game.execute_instruction_loop1 g origin definition (.Fixed amount) player 0#u16
      ⦃ r => r.next_id.val = g.next_id.val + amount.val ∧
        (seatAt r player).board.length = (seatAt g player).board.length + amount.val ∧
        TokenInventory.count (seatAt r player).board.val = TokenInventory.count (seatAt g player).board.val ⦄ := by
  unfold spells.Game.execute_instruction_loop1
  apply loop.spec_decr_nat
    (fun x => amount.val - x.2.val)
    (fun x => x.2.val ≤ amount.val ∧ x.1.next_id.val = g.next_id.val + x.2.val ∧
      (seatAt x.1 player).board.length = (seatAt g player).board.length + x.2.val ∧
      TokenInventory.count (seatAt x.1 player).board.val = TokenInventory.count (seatAt g player).board.val)
  · rintro ⟨current, n⟩ ⟨hn, hid, hlen, hphysical⟩
    dsimp only at hn hid hlen hphysical
    by_cases more : n.val < amount.val
    · step with creates_one current origin definition player amount n more
        (by omega) (by scalar_tac) as ⟨out, next, iteration, board, hnext, hiteration, hboard, result⟩
      simp only [result, seat_updated] at *
      have length : board.length = (seatAt current player).board.length + 1 := by
        change board.val.length = _
        rw [hboard, List.length_append, List.length_singleton]
      have physical : TokenInventory.count board.val = TokenInventory.count (seatAt current player).board.val := by
        rw [hboard]
        apply TokenInventory.token_append
        rfl
      omega
    · step with finished current origin definition player amount n (by omega)
      simp_all
      omega
  · simp

/-- The shared runtime instruction uses the captured controller, independent of
whether its source is still on the battlefield. -/
@[step] theorem instruction (g : Game) (spell : StackSpell)
    (definition : tokens.Definition) (amount : U16) (first second : Bool)
    (ids : g.next_id.val + amount.val ≤ 240)
    (space : (seatAt g spell.controller).board.length + amount.val ≤ Usize.max) :
    spells.Game.execute_instruction g spell
      (.CreateTokens .Controller definition (.Fixed amount)) first second
      ⦃ r => r.1 = false ∧ r.2.next_id.val = g.next_id.val + amount.val ∧
        (seatAt r.2 spell.controller).board.length = (seatAt g spell.controller).board.length + amount.val ∧
        TokenInventory.count (seatAt r.2 spell.controller).board.val =
          TokenInventory.count (seatAt g spell.controller).board.val ⦄ := by
  simp only [spells.Game.execute_instruction, spells.PlayerBinding.resolve, bind_ok]
  step with allocates g spell.card definition spell.controller amount ids space
  simp_all

/-- The arithmetic budget is spent, never reset or silently truncated. This
local preservation lemma leaves initialization and ownership of finite creation
fuel to the composition theorem. -/
@[step] theorem consumes_fuel (g : Game) (spell : StackSpell)
    (definition : tokens.Definition) (amount : U16) (first second : Bool)
    (fuel : Nat) (enough : amount.val ≤ fuel)
    (ids : g.next_id.val + fuel ≤ 240)
    (space : (seatAt g spell.controller).board.length + fuel ≤ Usize.max) :
    spells.Game.execute_instruction g spell
      (.CreateTokens .Controller definition (.Fixed amount)) first second
      ⦃ r => r.1 = false ∧ r.2.next_id.val + (fuel - amount.val) ≤ 240 ∧
        (seatAt r.2 spell.controller).board.length + (fuel - amount.val) ≤ Usize.max ∧
        TokenInventory.count (seatAt r.2 spell.controller).board.val =
          TokenInventory.count (seatAt g spell.controller).board.val ⦄ := by
  step with instruction g spell definition amount first second (by omega) (by omega)
    as ⟨after, failed, allocated, board, physical⟩
  exact ⟨failed, by omega, by omega, physical⟩

#print axioms consumes_fuel
#print axioms instruction
#print axioms seat_updated
#print axioms allocates
end TokenCreation
