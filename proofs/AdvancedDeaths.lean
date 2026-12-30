import Mana
import SpellCharacteristics
import PermanentToughness

open Aeneas Aeneas.Std mtg_engine

namespace AdvancedDeaths
noncomputable section
open Mana

def dead (dt : Array Bool 240#usize) (p : Permanent) : Bool :=
  !(p.token.isNone && (p.card.val == 0 || p.card.val == 7 || p.card.val == 19 || p.card.val == 37)) && (decide ((PermanentToughness.effective p).toNat ≤ p.damage.val) || dt.val[p.id.val]!)

def survivors (dt : Array Bool 240#usize) (ps : List Permanent) := ps.filter (fun p => !(dead dt p))
def deaths (dt : Array Bool 240#usize) (ps : List Permanent) := (ps.filter (fun p => dead dt p && p.token.isNone)).map Permanent.card

theorem filter_take_succ {α} (ps : List α) (f : α → Bool) (i : Nat) (hi : i < ps.length) :
    (ps.take (i + 1)).filter f = (ps.take i).filter f ++ (if f ps[i] then [ps[i]] else []) := by
  rw [List.take_add_one]
  simp only [List.getElem?_eq_getElem hi, Option.toList_some, List.filter_append,
    List.filter_cons, List.filter_nil]

theorem survivors_succ (dt : Array Bool 240#usize) (ps : List Permanent) (i : Nat) (hi : i < ps.length) :
    survivors dt (ps.take (i + 1)) = survivors dt (ps.take i) ++ (if dead dt ps[i] then [] else [ps[i]]) := by
  unfold survivors
  rw [filter_take_succ ps _ i hi]
  cases dead dt ps[i] <;> rfl

theorem deaths_succ (dt : Array Bool 240#usize) (ps : List Permanent) (i : Nat) (hi : i < ps.length) :
    deaths dt (ps.take (i + 1)) = deaths dt (ps.take i) ++ (if dead dt ps[i] && ps[i].token.isNone then [ps[i].card] else []) := by
  unfold deaths
  rw [filter_take_succ ps _ i hi]
  cases dead dt ps[i] <;> cases ps[i].token <;> simp

theorem survivors_length (dt : Array Bool 240#usize) (ps : List Permanent) : (survivors dt ps).length ≤ ps.length := List.length_filter_le _ _
theorem deaths_length (dt : Array Bool 240#usize) (ps : List Permanent) : (deaths dt ps).length ≤ ps.length := by
  simp only [deaths, List.length_map]; exact List.length_filter_le _ _

@[step] theorem remove_loop_expanded (s : Seat) (dt : Array Bool 240#usize) (hb : s.board.length ≤ 240) (hg : s.graveyard.length ≤ 40)
    (hc : ∀ p ∈ s.board.val, p.card.val < 60)
    (hids : ∀ p ∈ s.board.val, p.id.val < 240)
    (ht : ∀ p ∈ s.board.val,
      PermanentToughness.Bounds p) :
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
    have hgl : seat.graveyard.length ≤ 280 := by
      change seat.graveyard.val.length ≤ 280
      rw [hgrave, List.length_append]
      have := deaths_length dt (s.board.val.take i.val)
      have := List.length_take_le i.val s.board.val
      have hg' : s.graveyard.val.length ≤ 40 := hg
      have hi' : i.val ≤ 240 := le_trans hi hb
      omega
    have hal : alive.length ≤ 240 := by
      change alive.val.length ≤ 240
      rw [halive]
      have := survivors_length dt (s.board.val.take i.val)
      have := List.length_take_le i.val s.board.val
      have hi' : i.val ≤ 240 := le_trans hi hb
      omega
    unfold Seat.remove_lethal_loop.body
    by_cases hlt : i < alloc.vec.Vec.len seat.board
    · have hidx : i.val < s.board.val.length := by rw [hboard] at hlt; scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨p, hp⟩
      have hp' : p = s.board.val[i.val] := by simpa [hboard] using hp
      have hcard : p.card.val < 60 := hc p (by rw [hp']; exact List.getElem_mem _)
      have hid : p.id.val < 240 := hids p (by rw [hp']; exact List.getElem_mem _)
      have dtbound : s.board.val[i.val].id.val < dt.val.length := by
        rw [Array.property]
        have original := hids s.board.val[i.val] (List.getElem_mem _)
        scalar_tac
      have htough := ht p (by rw [hp']; exact List.getElem_mem _)
      simp only [clone_permanent, bind_ok]
      rw [expanded_permanent_land_refines p hcard]
      simp only [bind_ok]
      split
      all_goals try
        step with PermanentToughness.lethal p (by omega) htough as ⟨threshold, hthreshold⟩
        rw [Foundation.engine_lethal_refines]
        simp only [bind_ok, MtgSpec.lethal]
        split
      all_goals try (
        step with UScalar.cast_inBounds_spec as ⟨index, hindex⟩
        step as ⟨hit, hhit⟩
        have hit_eq : hit = dt.val[p.id.val]! := by
          rw [hhit]
          simp [hindex, getElem!_pos, hid]
        rw [hit_eq]
        split)
      all_goals try split
      all_goals try step
      all_goals try step
      all_goals try simp_all [survivors_succ, deaths_succ, dead, List.append_assoc]
      all_goals try step
      all_goals try step
      all_goals try simp_all [survivors_succ, deaths_succ, dead, List.append_assoc]
      all_goals try split_ifs
      all_goals try step
      all_goals try step
      all_goals try simp_all [survivors_succ, deaths_succ, dead, List.append_assoc]
      all_goals try simp_all [List.getElem?_eq_getElem dtbound]
      all_goals try (cases token : s.board.val[i.val].token <;> simp_all)
      all_goals scalar_tac
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have he : i.val = s.board.length := by rw [hboard] at hlt; scalar_tac
      simpa [he] using And.intro hlife (And.intro hhand (And.intro hlib (And.intro hgrave halive)))
  · simp [survivors, deaths]

@[step] theorem remove_loop (s : Seat) (dt : Array Bool 240#usize) (hb : s.board.length ≤ 40) (hg : s.graveyard.length ≤ 40)
    (hc : ∀ p ∈ s.board.val, p.card.val < 52)
    (hids : ∀ p ∈ s.board.val, p.id.val < 80)
    (ht : ∀ p ∈ s.board.val,
      PermanentToughness.Bounds p) :
    Seat.remove_lethal_loop s dt (alloc.vec.Vec.new Permanent) 0#usize ⦃ r =>
      r.1 = s.life ∧ r.2.1 = s.hand ∧ r.2.2.1 = s.library ∧
      r.2.2.2.1.val = s.graveyard.val ++ deaths dt s.board.val ∧ r.2.2.2.2.val = survivors dt s.board.val ⦄ := by
  exact remove_loop_expanded s dt (by omega) hg
    (fun p hp => by have := hc p hp; omega) (fun p hp => by have := hids p hp; omega) ht

@[step] theorem remove_checked (s : Seat) (dt : Array Bool 240#usize) (hb : s.board.length ≤ 40) (hg : s.graveyard.length ≤ 40)
    (hc : ∀ p ∈ s.board.val, p.card.val < 52)
    (hids : ∀ p ∈ s.board.val, p.id.val < 80)
    (ht : ∀ p ∈ s.board.val,
      PermanentToughness.Bounds p) :
    Seat.remove_lethal s dt ⦃ r => r.life = s.life ∧ r.hand = s.hand ∧ r.library = s.library ∧
      r.graveyard.val = s.graveyard.val ++ deaths dt s.board.val ∧ r.board.val = survivors dt s.board.val ⦄ := by
  unfold Seat.remove_lethal
  step with remove_loop s dt hb hg hc hids ht
  simp_all

@[step] theorem remove_checked_expanded (s : Seat) (dt : Array Bool 240#usize)
    (hb : s.board.length ≤ 240) (hg : s.graveyard.length ≤ 40)
    (hc : ∀ p ∈ s.board.val, p.card.val < 60)
    (hids : ∀ p ∈ s.board.val, p.id.val < 240)
    (ht : ∀ p ∈ s.board.val, PermanentToughness.Bounds p) :
    Seat.remove_lethal s dt ⦃ r => r.life = s.life ∧ r.hand = s.hand ∧ r.library = s.library ∧
      r.graveyard.val = s.graveyard.val ++ deaths dt s.board.val ∧ r.board.val = survivors dt s.board.val ⦄ := by
  unfold Seat.remove_lethal
  step with remove_loop_expanded s dt hb hg hc hids ht
  simp_all

/-- Physical cards partition into survivors and graveyard entries; tokens vanish. -/
theorem partition (dt : Array Bool 240#usize) (ps : List Permanent) :
    (((survivors dt ps).filter (fun p => p.token.isNone)).map Permanent.card ++ deaths dt ps).Perm
      ((ps.filter (fun p => p.token.isNone)).map Permanent.card) := by
  induction ps with
  | nil => simp [survivors, deaths]
  | cons p ps ih =>
    cases ht : p.token <;> cases hd : dead dt p
    all_goals simp only [survivors, deaths, List.filter_cons, ht, Option.isNone_none,
      Option.isNone_some, hd, Bool.not_false, Bool.not_true, Bool.false_and,
      Bool.true_and, Bool.false_eq_true, ↓reduceIte, List.map_cons]
    · exact ih.cons p.card
    · apply List.Perm.trans List.perm_append_comm
      simpa [survivors, deaths] using (List.perm_append_comm.trans ih).cons p.card
    · exact ih
    · exact ih

/-- The old physical inventory equality needs the preserved no-token premise. -/
theorem partition_physical (dt : Array Bool 240#usize) (ps : List Permanent)
    (physical : ∀ p ∈ ps, p.token = none) :
    ((survivors dt ps).map Permanent.card ++ deaths dt ps).Perm (ps.map Permanent.card) := by
  have original : ps.filter (fun p => p.token.isNone) = ps := by
    apply List.filter_eq_self.mpr
    intro p hp
    simp [physical p hp]
  have retained : (survivors dt ps).filter (fun p => p.token.isNone) = survivors dt ps := by
    apply List.filter_eq_self.mpr
    intro p hp
    have member := (List.mem_filter.mp hp).1
    simp [physical p member]
  simpa only [original,retained] using partition dt ps

/-- IDs and survivor order are retained exactly, including damage and control history. -/
theorem survivor_origin (dt : Array Bool 240#usize) (ps : List Permanent) (p : Permanent) :
    p ∈ survivors dt ps ↔ p ∈ ps ∧ dead dt p = false := by simp [survivors]

theorem survivors_sublist (dt : Array Bool 240#usize) (ps : List Permanent) :
    (survivors dt ps).Sublist ps := List.filter_sublist

end
end AdvancedDeaths
