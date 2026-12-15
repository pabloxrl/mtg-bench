import CombatMenus

open Aeneas Aeneas.Std mtg_engine

namespace CombatDeaths
open Mana

def dead (p : Permanent) : Bool :=
  !(p.card.val == 0 || p.card.val == 7 || p.card.val == 19) && decide ((facts p.card).toughness.val ≤ p.damage.val)

def survivors (ps : List Permanent) := ps.filter (fun p => !(dead p))
def deaths (ps : List Permanent) := (ps.filter dead).map Permanent.card

theorem filter_take_succ {α} (ps : List α) (f : α → Bool) (i : Nat) (hi : i < ps.length) :
    (ps.take (i + 1)).filter f = (ps.take i).filter f ++ (if f ps[i] then [ps[i]] else []) := by
  rw [List.take_add_one]
  simp only [List.getElem?_eq_getElem hi, Option.toList_some, List.filter_append,
    List.filter_cons, List.filter_nil]

theorem survivors_succ (ps : List Permanent) (i : Nat) (hi : i < ps.length) :
    survivors (ps.take (i + 1)) = survivors (ps.take i) ++ (if dead ps[i] then [] else [ps[i]]) := by
  unfold survivors
  rw [filter_take_succ ps _ i hi]
  cases dead ps[i] <;> rfl

theorem deaths_succ (ps : List Permanent) (i : Nat) (hi : i < ps.length) :
    deaths (ps.take (i + 1)) = deaths (ps.take i) ++ (if dead ps[i] then [ps[i].card] else []) := by
  unfold deaths
  rw [filter_take_succ ps _ i hi]
  cases dead ps[i] <;> simp

theorem survivors_length (ps : List Permanent) : (survivors ps).length ≤ ps.length := List.length_filter_le _ _
theorem deaths_length (ps : List Permanent) : (deaths ps).length ≤ ps.length := by
  simp only [deaths, List.length_map]; exact List.length_filter_le _ _

@[step] theorem remove_loop (s : Seat) (hb : s.board.length ≤ 40) (hg : s.graveyard.length ≤ 40)
    (hc : ∀ p ∈ s.board.val, p.card.val < 32) :
    Seat.remove_lethal_loop s (alloc.vec.Vec.new Permanent) 0#usize ⦃ r =>
      r.1 = s.life ∧ r.2.1 = s.hand ∧ r.2.2.1 = s.library ∧
      r.2.2.2.1.val = s.graveyard.val ++ deaths s.board.val ∧ r.2.2.2.2.val = survivors s.board.val ⦄ := by
  unfold Seat.remove_lethal_loop
  apply loop.spec_decr_nat
    (fun x => s.board.length - x.2.2.val)
    (fun x => x.2.2.val ≤ s.board.length ∧ x.1.life = s.life ∧ x.1.hand = s.hand ∧
      x.1.library = s.library ∧ x.1.board = s.board ∧
      x.1.graveyard.val = s.graveyard.val ++ deaths (s.board.val.take x.2.2.val) ∧
      x.2.1.val = survivors (s.board.val.take x.2.2.val))
  · rintro ⟨seat, alive, i⟩ ⟨hi, hlife, hhand, hlib, hboard, hgrave, halive⟩
    dsimp only at hi hlife hhand hlib hboard hgrave halive
    have hgl : seat.graveyard.length ≤ 80 := by
      change seat.graveyard.val.length ≤ 80
      rw [hgrave, List.length_append]
      have := deaths_length (s.board.val.take i.val)
      have := List.length_take_le i.val s.board.val
      have hg' : s.graveyard.val.length ≤ 40 := hg
      have hi' : i.val ≤ 40 := le_trans hi hb
      omega
    have hal : alive.length ≤ 40 := by
      change alive.val.length ≤ 40
      rw [halive]
      have := survivors_length (s.board.val.take i.val)
      have := List.length_take_le i.val s.board.val
      have hi' : i.val ≤ 40 := le_trans hi hb
      omega
    unfold Seat.remove_lethal_loop.body
    by_cases hlt : i < alloc.vec.Vec.len seat.board
    · have hidx : i.val < s.board.val.length := by rw [hboard] at hlt; scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨p, hp⟩
      have hp' : p = s.board.val[i.val] := by simpa [hboard] using hp
      have hcard : p.card.val < 32 := hc p (by rw [hp']; exact List.getElem_mem _)
      simp only [clone_permanent, bind_ok]
      rw [land_refines p.card hcard]
      simp only [bind_ok]
      split_ifs with hland
      all_goals try
        rw [facts_refines p.card hcard]
        simp only [bind_ok]
        rw [Foundation.engine_lethal_refines]
        simp only [bind_ok, MtgSpec.lethal]
        split_ifs
      all_goals step
      all_goals step
      all_goals simp_all [survivors_succ, deaths_succ, dead, List.append_assoc]
      all_goals scalar_tac
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have he : i.val = s.board.length := by rw [hboard] at hlt; scalar_tac
      simpa [he] using And.intro hlife (And.intro hhand (And.intro hlib (And.intro hgrave halive)))
  · simp [survivors, deaths]

@[step] theorem remove_checked (s : Seat) (hb : s.board.length ≤ 40) (hg : s.graveyard.length ≤ 40)
    (hc : ∀ p ∈ s.board.val, p.card.val < 32) :
    Seat.remove_lethal s ⦃ r => r.life = s.life ∧ r.hand = s.hand ∧ r.library = s.library ∧
      r.graveyard.val = s.graveyard.val ++ deaths s.board.val ∧ r.board.val = survivors s.board.val ⦄ := by
  unfold Seat.remove_lethal
  step with remove_loop s hb hg hc
  simp_all

end CombatDeaths
