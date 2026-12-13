import CombatMenus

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

@[step] theorem attack_index (seats : Array Seat 2#usize) (actor : Usize)
    (ha : actor.val < 2) (id : U8)
    (hb : (seats.val[actor.val]'(by scalar_tac)).board.length ≤ 40)
    (hm : ∃ p ∈ (seats.val[actor.val]'(by scalar_tac)).board.val, p.id = id) :
    Game.apply_loop2 seats actor id 0#usize ⦃ r =>
      r.val < (seats.val[actor.val]'(by scalar_tac)).board.val.length ∧
      ((seats.val[actor.val]'(by scalar_tac)).board.val[r.val]?).map Permanent.id = some id ⦄ := by
  obtain ⟨p, hp, hid⟩ := hm
  obtain ⟨n, hn, he⟩ := List.getElem_of_mem hp
  unfold Game.apply_loop2
  apply loop.spec_decr_nat
    (fun i => (seats.val[actor.val]'(by scalar_tac)).board.val.length - i.val)
    (fun i => i.val ≤ n)
  · intro i hi
    unfold Game.apply_loop2.body
    step as ⟨seat, hs⟩
    have hidx : i.val < seat.board.val.length := by simp only [hs]; omega
    step as ⟨q, hq⟩
    by_cases h : q.id = id
    · simp only [h, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      refine ⟨by simpa [hs] using hidx, ?_⟩
      simp only [← hs, List.getElem?_eq_getElem hidx, Option.map_some]
      simpa [hq] using h
    · have hbool : (q.id != id) = true := by simpa using h
      simp only [hbool, ↓reduceIte]
      have hne : i.val ≠ n := by
        intro hi_eq
        apply h
        simpa [hq, hs, hi_eq, he] using hid
      step
      constructor <;> scalar_tac
  · simp

@[step] theorem combat_index (g : Game) (attacker : U8)
    (hb : g.combat.length ≤ 40) (hm : ∃ c ∈ g.combat.val, c.attacker = attacker) :
    Game.combat_index g attacker ⦃ r => r.val < g.combat.val.length ∧
      (g.combat.val[r.val]?).map Combat.attacker = some attacker ⦄ := by
  obtain ⟨c, hc, hid⟩ := hm
  obtain ⟨n, hn, he⟩ := List.getElem_of_mem hc
  unfold Game.combat_index Game.combat_index_loop
  apply loop.spec_decr_nat
    (fun i => g.combat.length - i.val)
    (fun i => i.val ≤ n)
  · intro i hi
    unfold Game.combat_index_loop.body
    have hidx : i.val < g.combat.val.length := by omega
    step
    step as ⟨q, hq⟩
    by_cases h : q.attacker = attacker
    · simp only [h, ↓reduceIte, WP.spec_ok]
      refine ⟨hidx, ?_⟩
      simp only [List.getElem?_eq_getElem hidx, Option.map_some]
      simpa [hq] using h
    · simp only [h, ↓reduceIte]
      have hne : i.val ≠ n := by
        intro hi_eq
        apply h
        simpa [hq, hi_eq, he] using hid
      step
      constructor <;> scalar_tac
  · simp

end CombatLookup
