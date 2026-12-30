import generated.MtgEngine
open Aeneas Aeneas.Std mtg_engine
namespace CounterEffect

def seatAt (g : Game) (seat : Usize) (hi : seat.val < 2) : Seat :=
  g.seats.val[seat.val]'(by rw [Array.property]; exact hi)

/-- The actual counter-update loop changes only the selected object's count,
with exact addition and no saturation or truncation. Capacity remains an
explicit composition obligation. -/
@[step] theorem matching_step (g : Game) (amount : U16) (id : U8)
    (seat n : Usize) (hi : seat.val < 2)
    (hn : n.val < (seatAt g seat hi).board.length)
    (hit : ((seatAt g seat hi).board.val[n.val]'hn).id = id)
    (room : ((seatAt g seat hi).board.val[n.val]'hn).plus_one_counters.val + amount.val ≤ U16.max) :
    spells.Game.execute_instruction_loop2_loop0.body (.Fixed amount) id seat g n ⦃ r =>
      ∃ (count : U16) (next : Usize),
        count.val = ((seatAt g seat hi).board.val[n.val]'hn).plus_one_counters.val + amount.val ∧
        next.val = n.val + 1 ∧
        r = .cont ({g with
          seats := g.seats.set seat {seatAt g seat hi with
            board := (seatAt g seat hi).board.set n
              {((seatAt g seat hi).board.val[n.val]'hn) with plus_one_counters := count}}}, next) ⦄ := by
  have capacity := (seatAt g seat hi).board.property
  unfold spells.Game.execute_instruction_loop2_loop0.body
  step as ⟨s, hs⟩
  have he : s = seatAt g seat hi := by simpa [seatAt] using hs
  subst s
  have inside : n < alloc.vec.Vec.len (seatAt g seat hi).board := by scalar_tac
  simp only [seatAt] at inside
  simp only [inside, ↓reduceIte]
  step as ⟨p, hp⟩
  have hep : p = (seatAt g seat hi).board.val[n.val]'hn := by simpa [seatAt] using hp
  simp only [seatAt] at hep hit room capacity
  simp only [hep, hit, ↓reduceIte, spells.Quantity.value, bind_ok]
  step as ⟨s1, back, hs1, hback⟩
  step as ⟨p1, back1, hp1, hback1⟩
  step as ⟨count, count_eq⟩
  step as ⟨next, next_eq⟩
  refine ⟨count, next, ?_, next_eq, ?_⟩
  · simpa [hs1, hp1, seatAt] using count_eq
  · simp only [hback, hback1, hs1, hp1, seatAt]

#print axioms matching_step

/-- Nonmatching object identities preserve the complete game state. -/
@[step] theorem other_step (g : Game) (amount : U16) (id : U8)
    (seat n : Usize) (hi : seat.val < 2)
    (hn : n.val < (seatAt g seat hi).board.length)
    (miss : ((seatAt g seat hi).board.val[n.val]'hn).id ≠ id) :
    spells.Game.execute_instruction_loop2_loop0.body (.Fixed amount) id seat g n ⦃ r =>
      ∃ next : Usize, next.val = n.val + 1 ∧ r = .cont (g, next) ⦄ := by
  have capacity := (seatAt g seat hi).board.property
  unfold spells.Game.execute_instruction_loop2_loop0.body
  step as ⟨s, hs⟩
  have he : s = seatAt g seat hi := by simpa [seatAt] using hs
  subst s
  have inside : n < alloc.vec.Vec.len (seatAt g seat hi).board := by scalar_tac
  simp only [seatAt] at inside
  simp only [inside, ↓reduceIte]
  step as ⟨p, hp⟩
  have hep : p = (seatAt g seat hi).board.val[n.val]'hn := by simpa [seatAt] using hp
  simp only [seatAt] at hep miss capacity
  simp only [hep, miss, ↓reduceIte]
  step as ⟨next, next_eq⟩
  exact ⟨next, next_eq, rfl⟩

#print axioms other_step

end CounterEffect
