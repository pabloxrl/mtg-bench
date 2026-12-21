import SpellTargets

open Aeneas Aeneas.Std mtg_engine

namespace SpellStateBased
noncomputable section
open Mana

def dead (dt : Array Bool 80#usize) (p : Permanent) : Bool :=
  !SpellTargets.land (facts p.card).card_type && (decide ((((facts p.card).toughness.val : Int) + p.temporary.toughness.val).toNat ≤ p.damage.val) || dt.val[p.id.val]!)

def survivors (dt : Array Bool 80#usize) (ps : List Permanent) := ps.filter (fun p => !(dead dt p))
def deaths (dt : Array Bool 80#usize) (ps : List Permanent) := (ps.filter (dead dt)).map Permanent.card

theorem filter_take_succ {α} (ps : List α) (f : α → Bool) (i : Nat) (hi : i < ps.length) :
    (ps.take (i + 1)).filter f = (ps.take i).filter f ++ (if f ps[i] then [ps[i]] else []) := by
  rw [List.take_add_one]
  simp only [List.getElem?_eq_getElem hi, Option.toList_some, List.filter_append,
    List.filter_cons, List.filter_nil]

theorem survivors_succ (dt : Array Bool 80#usize) (ps : List Permanent) (i : Nat) (hi : i < ps.length) :
    survivors dt (ps.take (i + 1)) = survivors dt (ps.take i) ++ (if dead dt ps[i] then [] else [ps[i]]) := by
  unfold survivors
  rw [filter_take_succ ps _ i hi]
  cases dead dt ps[i] <;> rfl

theorem deaths_succ (dt : Array Bool 80#usize) (ps : List Permanent) (i : Nat) (hi : i < ps.length) :
    deaths dt (ps.take (i + 1)) = deaths dt (ps.take i) ++ (if dead dt ps[i] then [ps[i].card] else []) := by
  unfold deaths
  rw [filter_take_succ ps _ i hi]
  cases dead dt ps[i] <;> simp

theorem survivors_length (dt : Array Bool 80#usize) (ps : List Permanent) : (survivors dt ps).length ≤ ps.length := List.length_filter_le _ _
theorem deaths_length (dt : Array Bool 80#usize) (ps : List Permanent) : (deaths dt ps).length ≤ ps.length := by
  simp only [deaths, List.length_map]; exact List.length_filter_le _ _

@[step] theorem remove_loop (s : Seat) (dt : Array Bool 80#usize) (hb : s.board.length ≤ 40) (hg : s.graveyard.length ≤ 40)
    (hc : ∀ p ∈ s.board.val, p.card.val < 46)
    (hids : ∀ p ∈ s.board.val, p.id.val < 80)
    (ht : ∀ p ∈ s.board.val,
      (facts p.card).toughness.val ≤ 32767 ∧
      -32768 ≤ ((facts p.card).toughness.val : Int) + p.temporary.toughness.val ∧
      ((facts p.card).toughness.val : Int) + p.temporary.toughness.val ≤ 32767) :
    Seat.remove_lethal_loop s dt (alloc.vec.Vec.new Permanent) 0#usize ⦃ r =>
      r.1 = s.life ∧ r.2.1 = s.hand ∧ r.2.2.1 = s.library ∧
      r.2.2.2.1.val = s.graveyard.val ++ deaths dt s.board.val ∧ r.2.2.2.2.val = survivors dt s.board.val ⦄ := by
  unfold Seat.remove_lethal_loop
  apply loop.spec_decr_nat
    (fun x => s.board.length - x.2.2.val)
    (fun x => x.2.2.val ≤ s.board.length ∧ x.1.life = s.life ∧ x.1.hand = s.hand ∧
      x.1.library = s.library ∧ x.1.board = s.board ∧
      x.1.graveyard.val = s.graveyard.val ++ deaths dt (s.board.val.take x.2.2.val) ∧
      x.2.1.val = survivors dt (s.board.val.take x.2.2.val))
  · rintro ⟨seat, alive, i⟩ ⟨hi, hlife, hhand, hlib, hboard, hgrave, halive⟩
    dsimp only at hi hlife hhand hlib hboard hgrave halive
    have hgl : seat.graveyard.length ≤ 80 := by
      change seat.graveyard.val.length ≤ 80
      rw [hgrave, List.length_append]
      have := deaths_length dt (s.board.val.take i.val)
      have := List.length_take_le i.val s.board.val
      have hg' : s.graveyard.val.length ≤ 40 := hg
      have hi' : i.val ≤ 40 := le_trans hi hb
      omega
    have hal : alive.length ≤ 40 := by
      change alive.val.length ≤ 40
      rw [halive]
      have := survivors_length dt (s.board.val.take i.val)
      have := List.length_take_le i.val s.board.val
      have hi' : i.val ≤ 40 := le_trans hi hb
      omega
    unfold Seat.remove_lethal_loop.body
    by_cases hlt : i < alloc.vec.Vec.len seat.board
    · have hidx : i.val < s.board.val.length := by rw [hboard] at hlt; scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨p, hp⟩
      have hp' : p = s.board.val[i.val] := by simpa [hboard] using hp
      have hcard : p.card.val < 46 := hc p (by rw [hp']; exact List.getElem_mem _)
      have hid : p.id.val < 80 := hids p (by rw [hp']; exact List.getElem_mem _)
      have htough := ht p (by rw [hp']; exact List.getElem_mem _)
      simp only [clone_permanent, bind_ok]
      rw [SpellTargets.land_refines p.card hcard]
      simp only [bind_ok]
      split_ifs with hland
      all_goals try
        step with SpellCharacteristics.lethal_toughness_refines p (facts p.card)
          (catalog_facts_refines p.card hcard) htough.1 htough.2 as ⟨threshold, hthreshold⟩
        rw [Foundation.engine_lethal_refines]
        simp only [bind_ok, MtgSpec.lethal]
        split_ifs
      all_goals try (
        step with UScalar.cast_inBounds_spec as ⟨index, hindex⟩
        step as ⟨hit, hhit⟩
        have hit_eq : hit = dt.val[p.id.val]! := by
          rw [hhit]
          simp [hindex, getElem!_pos, hid]
        rw [hit_eq]
        split_ifs)
      all_goals step
      all_goals step
      all_goals simp_all [survivors_succ, deaths_succ, dead, List.append_assoc]
      all_goals scalar_tac
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have he : i.val = s.board.length := by rw [hboard] at hlt; scalar_tac
      simpa [he] using And.intro hlife (And.intro hhand (And.intro hlib (And.intro hgrave halive)))
  · simp [survivors, deaths]

@[step] theorem remove_checked (s : Seat) (dt : Array Bool 80#usize) (hb : s.board.length ≤ 40) (hg : s.graveyard.length ≤ 40)
    (hc : ∀ p ∈ s.board.val, p.card.val < 46)
    (hids : ∀ p ∈ s.board.val, p.id.val < 80)
    (ht : ∀ p ∈ s.board.val,
      (facts p.card).toughness.val ≤ 32767 ∧
      -32768 ≤ ((facts p.card).toughness.val : Int) + p.temporary.toughness.val ∧
      ((facts p.card).toughness.val : Int) + p.temporary.toughness.val ≤ 32767) :
    Seat.remove_lethal s dt ⦃ r => r.life = s.life ∧ r.hand = s.hand ∧ r.library = s.library ∧
      r.graveyard.val = s.graveyard.val ++ deaths dt s.board.val ∧ r.board.val = survivors dt s.board.val ⦄ := by
  unfold Seat.remove_lethal
  step with remove_loop s dt hb hg hc hids ht
  simp_all

/-- The state-based action partitions the existing board; it creates no cards. -/
theorem partition (dt : Array Bool 80#usize) (ps : List Permanent) :
    ((survivors dt ps).map Permanent.card ++ deaths dt ps).Perm (ps.map Permanent.card) := by
  induction ps with
  | nil => simp [survivors, deaths]
  | cons p ps ih =>
    cases hd : dead dt p
    · simpa [survivors, deaths, hd] using ih.cons p.card
    · simp only [survivors, deaths, List.filter_cons, hd, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, List.map_cons]
      apply List.Perm.trans List.perm_append_comm
      simpa [survivors, deaths] using (List.perm_append_comm.trans ih).cons p.card

/-- IDs and survivor order are retained exactly, including damage and control history. -/
theorem survivor_origin (dt : Array Bool 80#usize) (ps : List Permanent) (p : Permanent) :
    p ∈ survivors dt ps ↔ p ∈ ps ∧ dead dt p = false := by simp [survivors]

theorem survivors_sublist (dt : Array Bool 80#usize) (ps : List Permanent) :
    (survivors dt ps).Sublist ps := List.filter_sublist

#print axioms remove_loop
#print axioms remove_checked
end
end SpellStateBased
