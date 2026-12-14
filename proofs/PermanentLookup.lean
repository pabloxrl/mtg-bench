import Mana

open Aeneas Aeneas.Std mtg_engine

namespace CombatLookup
open Mana

/-- Lookup is total when the referenced permanent exists and its ID is unique. -/
@[step] theorem permanent_loop (board : alloc.vec.Vec Permanent) (target : Permanent)
    (hb : board.length ≤ 40) (hm : target ∈ board.val)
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
    (hb : (TwoDeck.atPlayer g.seats (TwoDeck.player player)).board.length ≤ 40)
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

end CombatLookup
