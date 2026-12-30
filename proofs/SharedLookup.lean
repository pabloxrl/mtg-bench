import Mana

open Aeneas Aeneas.Std mtg_engine

namespace SharedLookup
open Mana

/-- Lookup is total when the referenced permanent exists and its ID is unique. -/
@[step] theorem permanent_loop (board : alloc.vec.Vec Permanent) (target : Permanent)
    (hb : board.length ≤ 240) (hm : target ∈ board.val)
    (hu : ∀ p ∈ board.val, p.id = target.id → p = target) :
    Game.permanent_loop target.id board 0#usize ⦃ r => r = some target ⦄ := by
  obtain ⟨n, hn, he⟩ := List.getElem_of_mem hm
  unfold Game.permanent_loop
  apply loop.spec_decr_nat
    (fun i => board.length - i.val)
    (fun i => i.val ≤ n)
  · intro i hi
    unfold Game.permanent_loop.body
    have hidx : i.val < board.val.length := by omega
    have hlt : i < alloc.vec.Vec.len board := by scalar_tac
    simp only [hlt, ↓reduceIte]
    step as ⟨p, hp⟩
    by_cases hid : p.id = target.id
    · simp only [hid, ↓reduceIte, clone_permanent, bind_ok, WP.spec_ok]
      rw [hu p (by rw [hp]; exact List.getElem_mem _) hid]
    · simp only [hid, ↓reduceIte]
      have hne : i.val ≠ n := by
        intro h
        apply hid
        simpa [hp, h] using congrArg Permanent.id he
      step
      constructor <;> scalar_tac
  · simp

@[step] theorem permanent (g : Game) (player : Player) (target : Permanent)
    (hb : (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.length ≤ 240)
    (hm : target ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val)
    (hu : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val,
      p.id = target.id → p = target) :
    Game.permanent g player target.id ⦃ r => r = some target ⦄ := by
  unfold Game.permanent
  rw [Foundation.player_index_refines]
  cases player <;> simp only [bind_ok]
  all_goals
    simp only [TwoDeck.player, TwoDeck.atPlayer] at hb hm hu
    step as ⟨seat, hs⟩
    step with permanent_loop seat.board target (by simpa [hs] using hb)
      (by simpa [hs] using hm) (by simpa [hs] using hu)
    assumption

end SharedLookup

namespace SharedLookup
open Aeneas Aeneas.Std mtg_engine Mana

/-- A missing combat participant is a total lookup result, not a failed unwrap. -/
@[step] theorem permanent_absent_loop (board : alloc.vec.Vec Permanent) (id : U8)
    (hb : board.length ≤ 240) (hn : ∀ p ∈ board.val, p.id ≠ id) :
    Game.permanent_loop id board 0#usize ⦃ r => r = none ⦄ := by
  unfold Game.permanent_loop
  apply loop.spec_decr_nat
    (fun i => board.length - i.val)
    (fun i => i.val ≤ board.length)
  · intro i hi
    unfold Game.permanent_loop.body
    by_cases hlt : i < alloc.vec.Vec.len board
    · have hidx : i.val < board.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨p, hp⟩
      have hid : p.id ≠ id := hn p (by rw [hp]; exact List.getElem_mem _)
      simp only [hid, ↓reduceIte]
      step
      constructor <;> scalar_tac
    · simp [hlt]
  · simp

@[step] theorem permanent_total_loop (board : alloc.vec.Vec Permanent) (id : U8)
    (hb : board.length ≤ 240)
    (hu : ∀ p ∈ board.val, ∀ q ∈ board.val, p.id = q.id → p = q) :
    Game.permanent_loop id board 0#usize
      ⦃ r => r = board.val.find? (fun p => p.id == id) ⦄ := by
  cases hf : board.val.find? (fun p => p.id == id) with
  | none =>
    apply permanent_absent_loop board id hb
    intro p hp
    simpa using List.find?_eq_none.mp hf p hp
  | some p =>
    have hp := List.mem_of_find?_eq_some hf
    have hid : p.id = id := by simpa using List.find?_some hf
    rw [← hid]
    apply permanent_loop board p hb hp
    intro q hq hqi
    exact hu q hq p hp hqi

@[step] theorem permanent_total (g : Game) (player : Player) (id : U8)
    (hb : (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.length ≤ 240)
    (hu : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val,
      ∀ q ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val,
      p.id = q.id → p = q) :
    Game.permanent g player id ⦃ r =>
      r = (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.val.find? (fun p => p.id == id) ⦄ := by
  unfold Game.permanent
  rw [Foundation.player_index_refines]
  cases player <;> simp only [bind_ok]
  all_goals
    simp only [TwoDeck.player, TwoDeck.atPlayer] at hb hu ⊢
    step as ⟨seat, hs⟩
    step with permanent_total_loop seat.board id (by simpa [hs] using hb)
      (by simpa [hs] using hu) as ⟨r, hr⟩
    simpa [hs] using hr

end SharedLookup
