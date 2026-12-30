import CounterEffect
open Aeneas Aeneas.Std mtg_engine
namespace CounterScan
open CounterEffect (seatAt matching_step other_step)
private theorem exact_result {α : Type} (m : Result α) (P : α → Prop)
    (h : m ⦃ r => P r ⦄) : ∃ value, m = .ok value ∧ P value := by
  cases m using Result.cases <;> simp_all

/-- Keep every non-counter field and model the count with an unbounded natural. -/
def view (p : Permanent) : Permanent × Nat :=
  ({p with plus_one_counters := 0#u16}, p.plus_one_counters.val)

theorem view_injective : Function.Injective view := by
  intro a b h
  have other := congrArg Prod.fst h
  have count := congrArg Prod.snd h
  have hc : a.plus_one_counters = b.plus_one_counters := UScalar.eq_of_val_eq count
  cases a; cases b
  simp_all [view]

def changed (amount : U16) (p : Permanent) : Permanent × Nat :=
  ({p with plus_one_counters := 0#u16}, p.plus_one_counters.val + amount.val)

theorem changed_refines (p : Permanent) (amount count : U16)
    (h : count.val = p.plus_one_counters.val + amount.val) :
    view {p with plus_one_counters := count} = changed amount p := by
  simp [view, changed, h]

def packed (g : Game) :=
  (g.seats,g.active,g.actor,g.turn,g.phase,g.rng,g.next_id,g.land_played,
    g.priority_point,g.mana,g.stack,g.triggers,g.priority,g.combat,g.first_damage_step,
    g.early_participants,g.kept,g.declarations,g.mulligans,g.bottom,g.outcome)

@[step] theorem finished (g : Game) (amount : U16) (id : U8)
    (seat n : Usize) (hi : seat.val < 2)
    (hn : (seatAt g seat hi).board.length ≤ n.val) :
    spells.Game.execute_instruction_loop2_loop0.body (.Fixed amount) id seat g n ⦃ r =>
      r = .done (packed g) ⦄ := by
  unfold spells.Game.execute_instruction_loop2_loop0.body
  step as ⟨s,hs⟩
  have he : s = seatAt g seat hi := by simpa [seatAt] using hs
  have hnot : ¬n < alloc.vec.Vec.len s.board := by rw [he]; scalar_tac
  simp only [hnot,↓reduceIte,WP.spec_ok]
  rfl

def changePrefix (amount : U16) (id : U8) (ps : List Permanent) (n : Nat) :
    List (Permanent × Nat) :=
  ps.mapIdx (fun i p => if i < n ∧ p.id = id then changed amount p else view p)

@[simp] theorem prefix_length (amount : U16) (id : U8) (ps : List Permanent) (n : Nat) :
    (changePrefix amount id ps n).length = ps.length := by simp [changePrefix]

theorem prefix_get (amount : U16) (id : U8) (ps : List Permanent) (n i : Nat)
    (hi : i < ps.length) :
    (changePrefix amount id ps n)[i]'(by simpa using hi) =
      if i < n ∧ ps[i].id = id then changed amount ps[i] else view ps[i] := by
  simp [changePrefix]

theorem prefix_succ (amount : U16) (id : U8) (ps : List Permanent) (n : Nat)
    (hn : n < ps.length) :
    changePrefix amount id ps (n+1) = (changePrefix amount id ps n).set n
      (if ps[n].id = id then changed amount ps[n] else view ps[n]) := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    have hj : j < ps.length := by simpa using hj1
    rw [prefix_get amount id ps (n+1) j hj,List.getElem_set]
    by_cases he : n = j
    · subst j; simp [hn]
    · simp only [he,↓reduceIte,prefix_get amount id ps n j hj]
      have hn' : j < n+1 ↔ j < n := by omega
      simp only [hn']

theorem prefix_start (amount : U16) (id : U8) (ps : List Permanent) :
    changePrefix amount id ps 0 = ps.map view := by
  apply List.ext_getElem
  · simp
  · intro i hi hj; simp [changePrefix]

theorem prefix_end (amount : U16) (id : U8) (ps : List Permanent) :
    changePrefix amount id ps ps.length = ps.map
      (fun p => if p.id = id then changed amount p else view p) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hn : i < ps.length := by simpa using hi
    simp [prefix_get amount id ps ps.length i hn,hn]

/-- The scan's next object is still exactly the original object. This lets
    arithmetic bounds be taken from initialized inputs instead of assuming
    them anew after every mutation. -/
theorem prefix_next (amount : U16) (id : U8) (ps : List Permanent)
    (board : alloc.vec.Vec Permanent) (n : Nat)
    (he : board.val.map view = changePrefix amount id ps n)
    (hn : n < ps.length) :
    ∃ hidx : n < board.val.length, board.val[n] = ps[n] := by
  have hlen : board.val.length = ps.length := by
    have h := congrArg List.length he
    simpa using h
  have hidx : n < board.val.length := by omega
  refine ⟨hidx,?_⟩
  apply view_injective
  have hget := congrArg (fun xs => xs[n]?) he
  simpa [List.getElem?_eq_getElem, hidx, hn, changePrefix] using hget

def withBoard (g : Game) (seat : Usize) (hi : seat.val < 2) (board : alloc.vec.Vec Permanent) : Game :=
  {g with seats := g.seats.set seat {seatAt g seat hi with board}}

@[simp] theorem seat_board (g : Game) (seat : Usize) (hi : seat.val < 2) (board : alloc.vec.Vec Permanent) :
    seatAt (withBoard g seat hi board) seat hi = {seatAt g seat hi with board} := by
  simp [withBoard,seatAt,Array.set_val_eq]

theorem board_twice (g : Game) (seat : Usize) (hi : seat.val < 2) (a b : alloc.vec.Vec Permanent) :
    withBoard (withBoard g seat hi a) seat hi b = withBoard g seat hi b := by
  simp only [withBoard,seatAt,Array.set_val_eq,List.getElem_set_self]
  congr 1
  apply Aeneas.Std.Array.ext
  simp [Array.set_val_eq,List.set_set]

theorem board_same (g : Game) (seat : Usize) (hi : seat.val < 2) :
    withBoard g seat hi (seatAt g seat hi).board = g := by
  have he : g.seats.set seat (seatAt g seat hi) = g.seats := by
    apply Aeneas.Std.Array.ext
    simp [seatAt,Array.set_val_eq,List.set_getElem_self]
  change {g with seats := g.seats.set seat (seatAt g seat hi)} = g
  rw [he]

def Safe (amount : U16) (p : Permanent) : Prop :=
  p.plus_one_counters.val + amount.val ≤ U16.max

/-- The arithmetic premises concern the initial board; the untouched suffix
    invariant establishes them at each actual runtime mutation. -/
@[step] theorem scan (g : Game) (amount : U16) (id : U8)
    (seat : Usize) (hi : seat.val < 2) 
    (hs : ∀ p ∈ (seatAt g seat hi).board.val, p.id = id → Safe amount p) :
    spells.Game.execute_instruction_loop2_loop0 g (.Fixed amount) id seat 0#usize ⦃ r =>
      ∃ board : alloc.vec.Vec Permanent,
        board.val.map view = (seatAt g seat hi).board.val.map
          (fun p => if p.id = id then changed amount p else view p) ∧
        r = packed (withBoard g seat hi board) ⦄ := by
  unfold spells.Game.execute_instruction_loop2_loop0
  apply loop.spec_decr_nat
    (fun x => (seatAt g seat hi).board.length - x.2.val)
    (fun x => x.2.val ≤ (seatAt g seat hi).board.length ∧ ∃ board : alloc.vec.Vec Permanent,
      x.1 = withBoard g seat hi board ∧ board.val.map view =
        changePrefix amount id (seatAt g seat hi).board.val x.2.val)
  · rintro ⟨current,n⟩ ⟨hn,board,hcurrent,hprefix⟩
    dsimp only at hn hcurrent hprefix ⊢
    subst current
    have hlen : board.length = (seatAt g seat hi).board.length := by
      have he := congrArg List.length hprefix
      simpa using he
    by_cases hlt : n.val < (seatAt g seat hi).board.length
    · obtain ⟨hidx,hobject⟩ := prefix_next amount id _ board n.val hprefix hlt
      by_cases hit : ((seatAt g seat hi).board.val[n.val]'hlt).id = id
      · have safe := hs _ (List.getElem_mem hlt) hit
        apply WP.spec_mono (matching_step (withBoard g seat hi board) amount id seat n hi
          (by simpa using hidx)
          (by simpa only [seat_board,hobject] using hit)
          (by simpa only [seat_board,hobject,Safe] using safe))
        rintro result ⟨count,next,happlied,hnext,rfl⟩
        simp only
        let updated := board.set n {board.val[n.val]'hidx with plus_one_counters := count}
        refine ⟨⟨by omega,updated,?_,?_⟩,by omega⟩
        · simpa only [updated,withBoard,seatAt,Array.set_val_eq,List.getElem_set_self] using board_twice g seat hi board updated
        · simp only [updated,alloc.vec.Vec.set_val_eq,List.map_set]
          rw [hnext,prefix_succ amount id _ n.val hlt,if_pos hit]
          rw [hprefix]
          congr 1
          rw [hobject]
          apply changed_refines
          simpa only [seat_board,hobject] using happlied
      · apply WP.spec_mono (other_step (withBoard g seat hi board) amount id seat n hi
          (by simpa using hidx)
          (by simpa only [seat_board,hobject] using hit))
        rintro result ⟨next,hnext,rfl⟩
        simp only
        refine ⟨⟨by omega,board,rfl,?_⟩,by omega⟩
        rw [hnext,prefix_succ amount id _ n.val hlt,if_neg hit,← hprefix]
        have he : (board.val.map view)[n.val]'(by simpa using hidx) =
            view ((seatAt g seat hi).board.val[n.val]'hlt) := by simp [hobject]
        rw [← he,List.set_getElem_self]
    · apply WP.spec_mono (finished (withBoard g seat hi board) amount id seat n hi (by simp only [seat_board]; omega))
      intro result hr
      rw [hr]
      simp only
      refine ⟨board,?_,rfl⟩
      have he : n.val = (seatAt g seat hi).board.length := by omega
      simpa only [he,prefix_end] using hprefix
  · refine ⟨by simp,(seatAt g seat hi).board,(board_same g seat hi).symm,?_⟩
    exact (prefix_start amount id (seatAt g seat hi).board.val).symm

@[step] theorem seat_step (g : Game) (amount : U16) (id : U8)
    (seat : Usize) (hi : seat.val < 2) 
    (hs : ∀ p ∈ (seatAt g seat hi).board.val, p.id = id → Safe amount p) :
    spells.Game.execute_instruction_loop2.body (.Fixed amount) id g seat ⦃ r =>
      ∃ (board : alloc.vec.Vec Permanent) (next : Usize),
        board.val.map view = (seatAt g seat hi).board.val.map
          (fun p => if p.id = id then changed amount p else view p) ∧
        next.val = seat.val + 1 ∧ r = .cont (withBoard g seat hi board,next) ⦄ := by
  obtain ⟨result,hr,board,hboard,hpacked⟩ := exact_result _ _ (scan g amount id seat hi hs)
  unfold spells.Game.execute_instruction_loop2.body
  have hlt : seat < 2#usize := by scalar_tac
  simp only [hlt,↓reduceIte]
  rw [hr,hpacked]
  simp only [packed,bind_ok]
  step as ⟨next,hnext⟩
  exact ⟨board,next,hboard,hnext,rfl⟩

def BoardResult (before after : alloc.vec.Vec Permanent) (amount : U16) (id : U8) : Prop :=
  after.val.map view = before.val.map
    (fun p => if p.id = id then changed amount p else view p)

@[step] theorem both_seats (g : Game) (amount : U16) (id : U8)
    (hs : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.id = id → Safe amount p) :
    spells.Game.execute_instruction_loop2 g (.Fixed amount) id 0#usize ⦃ r =>
      ∃ (board0 board1 : alloc.vec.Vec Permanent),
        BoardResult g.seats.val[0].board board0 amount id ∧
        BoardResult g.seats.val[1].board board1 amount id ∧
        r = withBoard (withBoard g 0#usize (by decide) board0) 1#usize (by decide) board1 ⦄ := by
  unfold spells.Game.execute_instruction_loop2
  unfold loop
  apply WP.spec_bind (seat_step g amount id 0#usize (by decide) (hs 0))
  rintro result ⟨board0,next0,hb0,hn0,rfl⟩
  have nextZero : next0 = 1#usize := by scalar_tac
  subst next0
  simp only
  let first := withBoard g 0#usize (by decide) board0
  have hseat : seatAt first 1#usize (by decide) = g.seats.val[1] := by
    simp [first,withBoard,seatAt,Array.set_val_eq,List.getElem_set]
  unfold loop
  apply WP.spec_bind (seat_step first amount id 1#usize (by decide)
    (by rw [hseat]; exact hs 1))
  rintro result ⟨board1,next1,hb1,hn1,rfl⟩
  have nextOne : next1 = 2#usize := by scalar_tac
  subst next1
  simp only
  unfold loop
  simp only [spells.Game.execute_instruction_loop2.body,lt_self_iff_false,↓reduceIte,bind_ok,WP.spec_ok]
  refine ⟨board0,board1,hb0,?_,rfl⟩
  simpa only [BoardResult,hseat] using hb1


#print axioms view_injective
#print axioms scan
#print axioms both_seats
end CounterScan
