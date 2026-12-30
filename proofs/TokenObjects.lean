import TokenCreation
open Aeneas Aeneas.Std mtg_engine
namespace TokenObjects
open TokenAllocation

def view (p : Permanent) : Nat × Permanent := (p.id.val, {p with id := 0#u8})

theorem view_injective : Function.Injective view := by
  intro a b same
  have ids := congrArg Prod.fst same
  have fields := congrArg Prod.snd same
  have id_eq : a.id = b.id := UScalar.eq_of_val_eq ids
  cases a; cases b
  simp_all [view]

def created (start : Nat) (origin : cards.Card) (definition : tokens.Definition)
    (amount : Nat) : List (Nat × Permanent) :=
  (List.range amount).map (fun i => (start+i, newborn 0#u8 origin definition))

theorem created_succ (start : Nat) (origin : cards.Card) (definition : tokens.Definition)
    (n : Nat) : created start origin definition (n+1) =
      created start origin definition n ++ [(start+n, newborn 0#u8 origin definition)] := by
  simp [created, List.range_succ]

@[simp] theorem created_length (start : Nat) (origin : cards.Card)
    (definition : tokens.Definition) (n : Nat) :
    (created start origin definition n).length = n := by simp [created]

def updated (g : Game) (player : Player) (board : alloc.vec.Vec Permanent) (next : U8) : Game :=
  {g with
    next_id := next,
    seats := g.seats.set (seatIndex player) {seatAt g player with board := board}}

@[simp] theorem updated_seat (g : Game) (player : Player)
    (board : alloc.vec.Vec Permanent) (next : U8) :
    seatAt (updated g player board next) player = {seatAt g player with board := board} :=
  TokenCreation.seat_updated g player board next

theorem updated_twice (g : Game) (player : Player) (board board1 : alloc.vec.Vec Permanent)
    (next next1 : U8) : updated (updated g player board next) player board1 next1 =
      updated g player board1 next1 := by
  simp only [updated, seatAt, Array.set_val_eq, List.getElem_set_self]
  congr 1
  apply Aeneas.Std.Array.ext
  simp [Array.set_val_eq, List.set_set]

theorem updated_initial (g : Game) (player : Player) :
    updated g player (seatAt g player).board g.next_id = g := by
  have restore : g.seats.set (seatIndex player) (seatAt g player) = g.seats := by
    apply Aeneas.Std.Array.ext
    simp [seatAt, Array.set_val_eq, List.set_getElem_self]
  change {g with seats := g.seats.set (seatIndex player) (seatAt g player)} = g
  rw [restore]

/-- Exact object sequence and full frame for the entire actual creation loop.
The independent view uses natural identities, while the actual objects retain
checked U8 identities. No source-presence premise is needed. -/
@[step] theorem exact_objects (g : Game) (origin : cards.Card)
    (definition : tokens.Definition) (player : Player) (amount : U16)
    (ids : g.next_id.val + amount.val ≤ 240)
    (space : (seatAt g player).board.length + amount.val ≤ Usize.max) :
    spells.Game.execute_instruction_loop1 g origin definition (.Fixed amount) player 0#u16
      ⦃ r => ∃ (board : alloc.vec.Vec Permanent) (next : U8),
        r = updated g player board next ∧ next.val = g.next_id.val + amount.val ∧
        board.val.map view = (seatAt g player).board.val.map view ++
          created g.next_id.val origin definition amount.val ⦄ := by
  unfold spells.Game.execute_instruction_loop1
  apply loop.spec_decr_nat
    (fun x => amount.val - x.2.val)
    (fun x => x.2.val ≤ amount.val ∧ ∃ (board : alloc.vec.Vec Permanent) (next : U8),
      x.1 = updated g player board next ∧ next.val = g.next_id.val + x.2.val ∧
      board.val.map view = (seatAt g player).board.val.map view ++
        created g.next_id.val origin definition x.2.val)
  · rintro ⟨current,n⟩ ⟨hn,board,next,hcurrent,hnext,hboard⟩
    dsimp only at hn hcurrent hnext hboard ⊢
    subst current
    have length : board.length = (seatAt g player).board.length + n.val := by
      have sizes := congrArg List.length hboard
      simpa using sizes
    by_cases more : n.val < amount.val
    · apply WP.spec_mono (creates_one (updated g player board next) origin definition player amount n more
        (by simp only [updated_seat]; omega) (by simp only [updated]; scalar_tac))
      rintro output ⟨next1,iteration,board1,hnext1,hiteration,hboard1,rfl⟩
      dsimp only
      refine ⟨⟨by omega,board1,next1,?_,?_,?_⟩,by omega⟩
      · exact updated_twice g player board board1 next next1
      · simp only [updated] at hnext1
        omega
      · rw [hboard1, List.map_append]
        simp only [updated_seat, List.map_cons, List.map_nil]
        rw [hboard, hiteration, created_succ, List.append_assoc]
        congr 2
        simp [view, newborn, updated, hnext]
    · apply WP.spec_mono (finished (updated g player board next) origin definition player amount n (by omega))
      rintro output rfl
      have final : n.val = amount.val := by omega
      exact ⟨board,next,rfl,by omega,by simpa [final] using hboard⟩
  · refine ⟨by simp, (seatAt g player).board, g.next_id, ?_, by simp, ?_⟩
    · exact (updated_initial g player).symm
    · simp [created]

#print axioms view_injective
#print axioms updated_twice
#print axioms updated_initial
#print axioms exact_objects
end TokenObjects
