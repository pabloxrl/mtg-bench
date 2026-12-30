import generated.MtgEngine
open Aeneas Aeneas.Std mtg_engine
namespace TokenAllocation

def seatIndex : Player → Usize
  | .One => 0#usize
  | .Two => 1#usize

theorem index_bound (player : Player) : (seatIndex player).val < 2 := by
  cases player <;> decide

def seatAt (g : Game) (player : Player) : Seat :=
  g.seats.val[(seatIndex player).val]'(by rw [Array.property]; exact index_bound player)

def newborn (id : U8) (origin : cards.Card) (definition : tokens.Definition) : Permanent :=
  { id := id, card := origin, token := some definition, tapped := false,
    sick := true, damage := 0#u16, plus_one_counters := 0#u16,
    temporary := spells.Temporary.NONE }

/-- One step of the actual creation loop allocates a fresh identity and appends
exactly the typed token. Explicit space and arithmetic premises are obligations
of composition, not an assertion that arbitrary repeated creation is bounded. -/
@[step] theorem creates_one (g : Game) (origin : cards.Card)
    (definition : tokens.Definition) (player : Player) (amount n : U16)
    (more : n.val < amount.val)
    (space : (seatAt g player).board.length < Usize.max)
    (identity : g.next_id.val < U8.max) :
    spells.Game.execute_instruction_loop1.body origin definition (.Fixed amount) player g n
      ⦃ r => ∃ (next : U8) (iteration : U16) (board : alloc.vec.Vec Permanent),
        next.val = g.next_id.val + 1 ∧ iteration.val = n.val + 1 ∧
        board.val = (seatAt g player).board.val ++ [newborn g.next_id origin definition] ∧
        r = .cont ({g with
          next_id := next,
          seats := g.seats.set (seatIndex player) {seatAt g player with board := board}}, iteration) ⦄ := by
  have player_index : Player.index player = .ok (seatIndex player) := by
    cases player <;> simp [Player.index, Player.Insts.CoreCmpPartialEqPlayer.eq, Player.read_discriminant, seatIndex]
  have owner := index_bound player
  have inside : n < amount := by scalar_tac
  unfold spells.Game.execute_instruction_loop1.body
  simp only [spells.Quantity.value, bind_ok, inside, ↓reduceIte, player_index]
  step with Array.index_mut_usize_spec g.seats (seatIndex player) (by simpa [Array.length] using owner) as ⟨seat, back, hs, hb⟩
  have he : seat = seatAt g player := by simpa [seatAt] using hs
  subst seat
  step as ⟨board, hboard⟩
  step as ⟨next, hnext⟩
  step as ⟨iteration, hiteration⟩
  refine ⟨next, iteration, board, hnext, hiteration, ?_, ?_⟩
  · simpa [newborn, seatAt] using hboard
  · simp [hb, seatAt]

@[step] theorem finished (g : Game) (origin : cards.Card)
    (definition : tokens.Definition) (player : Player) (amount n : U16)
    (done : amount.val ≤ n.val) :
    spells.Game.execute_instruction_loop1.body origin definition (.Fixed amount) player g n
      ⦃ r => r = .done g ⦄ := by
  have outside : ¬n < amount := by scalar_tac
  simp [spells.Game.execute_instruction_loop1.body, spells.Quantity.value, outside, Nat.not_lt.mpr done]

#print axioms creates_one
#print axioms finished
end TokenAllocation
