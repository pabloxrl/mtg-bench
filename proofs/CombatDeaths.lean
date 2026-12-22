import CombatMenus
import AdvancedDeaths

open Aeneas Aeneas.Std mtg_engine

namespace CombatDeaths
noncomputable section
open Mana

def dead (p : Permanent) : Bool :=
  !(p.card.val == 0 || p.card.val == 7 || p.card.val == 19 || p.card.val == 37) && decide ((((facts p.card).toughness.val : Int) + p.temporary.toughness.val).toNat ≤ p.damage.val)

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

/-- The state-based action now also consumes the simultaneous deathtouch
    ledger. The toughness-only filters above remain useful special cases. -/
@[step] theorem remove_loop (s : Seat) (dt : Array Bool 80#usize)
    (hb : s.board.length ≤ 40) (hg : s.graveyard.length ≤ 40)
    (hc : ∀ p ∈ s.board.val, p.card.val < 52) (hi : ∀ p ∈ s.board.val, p.id.val < 80)
    (ht : ∀ p ∈ s.board.val,
      (facts p.card).toughness.val ≤ 32767 ∧
      -32768 ≤ ((facts p.card).toughness.val : Int) + p.temporary.toughness.val ∧
      ((facts p.card).toughness.val : Int) + p.temporary.toughness.val ≤ 32767) :
    Seat.remove_lethal_loop s dt (alloc.vec.Vec.new Permanent) 0#usize ⦃ r =>
      r.1 = s.life ∧ r.2.1 = s.hand ∧ r.2.2.1 = s.library ∧
      r.2.2.2.1.val = s.graveyard.val ++ AdvancedDeaths.deaths dt s.board.val ∧
      r.2.2.2.2.val = AdvancedDeaths.survivors dt s.board.val ⦄ :=
  AdvancedDeaths.remove_loop s dt hb hg hc hi ht

@[step] theorem remove_checked (s : Seat) (dt : Array Bool 80#usize)
    (hb : s.board.length ≤ 40) (hg : s.graveyard.length ≤ 40)
    (hc : ∀ p ∈ s.board.val, p.card.val < 52) (hi : ∀ p ∈ s.board.val, p.id.val < 80)
    (ht : ∀ p ∈ s.board.val,
      (facts p.card).toughness.val ≤ 32767 ∧
      -32768 ≤ ((facts p.card).toughness.val : Int) + p.temporary.toughness.val ∧
      ((facts p.card).toughness.val : Int) + p.temporary.toughness.val ≤ 32767) :
    Seat.remove_lethal s dt ⦃ r => r.life = s.life ∧ r.hand = s.hand ∧ r.library = s.library ∧
      r.graveyard.val = s.graveyard.val ++ AdvancedDeaths.deaths dt s.board.val ∧
      r.board.val = AdvancedDeaths.survivors dt s.board.val ⦄ :=
  AdvancedDeaths.remove_checked s dt hb hg hc hi ht

end
end CombatDeaths
