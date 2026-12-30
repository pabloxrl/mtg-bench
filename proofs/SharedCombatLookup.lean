import CombatMenus
import PermanentLookup

open Aeneas Aeneas.Std mtg_engine

namespace SharedCombatLookup
open Mana

@[step] theorem attack_index (seats : Array Seat 2#usize) (actor : Usize)
    (ha : actor.val < 2) (id : U8)
    (hb : (seats.val[actor.val]'(by scalar_tac)).board.length ≤ 240)
    (hm : ∃ p ∈ (seats.val[actor.val]'(by scalar_tac)).board.val, p.id = id) :
    Game.apply_loop4 seats actor id 0#usize ⦃ r =>
      r.val < (seats.val[actor.val]'(by scalar_tac)).board.val.length ∧
      ((seats.val[actor.val]'(by scalar_tac)).board.val[r.val]?).map Permanent.id = some id ⦄ := by
  obtain ⟨p, hp, hid⟩ := hm
  obtain ⟨n, hn, he⟩ := List.getElem_of_mem hp
  unfold Game.apply_loop4
  apply loop.spec_decr_nat
    (fun i => (seats.val[actor.val]'(by scalar_tac)).board.val.length - i.val)
    (fun i => i.val ≤ n)
  · intro i hi
    unfold Game.apply_loop4.body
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
    (hb : g.combat.length ≤ 240) (hm : ∃ c ∈ g.combat.val, c.attacker = attacker) :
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

end SharedCombatLookup
