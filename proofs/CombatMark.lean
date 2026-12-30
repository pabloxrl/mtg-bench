import Mana

open Aeneas Aeneas.Std mtg_engine

namespace CombatMark

theorem permanent_injective : Function.Injective TwoDeck.permanent := by
  intro a b he
  cases a; cases b
  simp only [TwoDeck.permanent, TwoDeck.Permanent.mk.injEq] at he
  rcases he with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
  congr <;> try assumption
  all_goals first | scalar_tac | (cases_type spells.Temporary; simp_all; congr <;> scalar_tac)

def amount (damage : Array U16 240#usize) (id : Nat) : Nat := (damage.val[id]!).val

def marked (damage : Array U16 240#usize) (p : Permanent) : TwoDeck.Permanent :=
  {TwoDeck.permanent p with damage := p.damage.val + amount damage p.id.val}

def markPrefix (damage : Array U16 240#usize) (ps : List Permanent) (n : Nat) : List TwoDeck.Permanent :=
  ps.mapIdx (fun i p => if i < n then marked damage p else TwoDeck.permanent p)

@[simp] theorem markPrefix_length (damage : Array U16 240#usize) (ps : List Permanent) (n : Nat) :
    (markPrefix damage ps n).length = ps.length := by simp [markPrefix]

theorem markPrefix_get (damage : Array U16 240#usize) (ps : List Permanent) (n i : Nat)
    (hi : i < ps.length) :
    (markPrefix damage ps n)[i]'(by simpa using hi) = if i < n then marked damage ps[i] else TwoDeck.permanent ps[i] := by
  simp [markPrefix]

theorem markPrefix_succ (damage : Array U16 240#usize) (ps : List Permanent) (n : Nat)
    (hn : n < ps.length) :
    markPrefix damage ps (n + 1) = (markPrefix damage ps n).set n (marked damage ps[n]) := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    have hj : j < ps.length := by simpa using hj1
    rw [markPrefix_get damage ps (n+1) j hj, List.getElem_set]
    by_cases hnj : n = j
    · subst j; simp
    · simp only [hnj, ↓reduceIte, markPrefix_get damage ps n j hj]
      have he : j < n+1 ↔ j < n := by omega
      simp [he]

theorem markPrefix_end (damage : Array U16 240#usize) (ps : List Permanent) :
    markPrefix damage ps ps.length = ps.map (marked damage) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hn : i < ps.length := by simpa using hi
    simp [markPrefix_get damage ps ps.length i hn, hn]

@[step] theorem mark_loop (s : Seat) (damage : Array U16 240#usize)
    (hb : s.board.length ≤ 40) (hids : ∀ p ∈ s.board.val, p.id.val < 80)
    (hs : ∀ p ∈ s.board.val, p.damage.val + amount damage p.id.val ≤ 65535) :
    Seat.mark_damage_loop s damage 0#usize ⦃ r =>
      r.1 = s.life ∧ r.2.1 = s.hand ∧ r.2.2.1 = s.library ∧ r.2.2.2.1 = s.graveyard ∧
      r.2.2.2.2.val.map TwoDeck.permanent = s.board.val.map (marked damage) ⦄ := by
  unfold Seat.mark_damage_loop
  apply loop.spec_decr_nat
    (fun x => s.board.length - x.2.val)
    (fun x => x.2.val ≤ s.board.length ∧ x.1.life = s.life ∧ x.1.hand = s.hand ∧
      x.1.library = s.library ∧ x.1.graveyard = s.graveyard ∧
      x.1.board.val.map TwoDeck.permanent = markPrefix damage s.board.val x.2.val)
  · rintro ⟨seat, i⟩ ⟨hi, hlife, hhand, hlib, hgrave, hboard⟩
    dsimp only at hi hlife hhand hlib hgrave hboard
    have hlen : seat.board.val.length = s.board.val.length := by
      have he := congrArg List.length hboard
      simpa using he
    unfold Seat.mark_damage_loop.body
    by_cases hlt : i < alloc.vec.Vec.len seat.board
    · have hidx : i.val < seat.board.val.length := by scalar_tac
      have hiorig : i.val < s.board.val.length := by omega
      simp only [hlt, ↓reduceIte]
      step as ⟨p, hp⟩
      have hpold : p = s.board.val[i.val] := by
        apply permanent_injective
        have he := congrArg (fun ps => ps[i.val]?) hboard
        simpa [List.getElem?_map, List.getElem?_eq_getElem hidx,
          List.getElem?_eq_getElem (by simpa using hiorig : i.val < (markPrefix damage s.board.val i.val).length),
          markPrefix_get damage s.board.val i.val i.val hiorig, hp] using he
      have hpid := hids p (by rw [hpold]; exact List.getElem_mem _)
      have hsum := hs p (by rw [hpold]; exact List.getElem_mem _)
      step with UScalar.cast_inBounds_spec as ⟨pid, hpid_eq⟩
      step as ⟨d, hd⟩
      have hdval : d.val = amount damage p.id.val := by
        have in_damage : p.id.val < damage.val.length := by rw [Array.property]; change p.id.val < 240; omega
        simp [amount, hd, hpid_eq, List.getElem?_eq_getElem in_damage]
      step as ⟨p1, back, hp1, hback⟩
      have hp1eq : p1 = p := hp1.trans hp.symm
      subst p1
      step as ⟨newDamage, hnew⟩
      have hnewval : newDamage.val = p.damage.val + amount damage p.id.val := by
        simpa only [← hp, hdval] using hnew
      step as ⟨next, hnext⟩
      refine ⟨by scalar_tac, hlife, hhand, hlib, hgrave, ?_, by scalar_tac⟩
      simp only [hback, alloc.vec.Vec.set_val_eq, List.map_set, hboard, hnext, ← hp]
      rw [markPrefix_succ damage s.board.val i.val hiorig]
      congr 1
      simp [marked, TwoDeck.permanent, ← hpold, hnewval]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have he : i.val = s.board.val.length := by scalar_tac
      refine ⟨hlife, hhand, hlib, hgrave, ?_⟩
      simpa [he, markPrefix_end] using hboard
  · simp [markPrefix]
    apply List.ext_getElem <;> simp

@[step] theorem mark_checked (s : Seat) (damage : Array U16 240#usize)
    (hb : s.board.length ≤ 40) (hids : ∀ p ∈ s.board.val, p.id.val < 80)
    (hs : ∀ p ∈ s.board.val, p.damage.val + amount damage p.id.val ≤ 65535) :
    Seat.mark_damage s damage ⦃ r => r.life = s.life ∧ r.hand = s.hand ∧
      r.library = s.library ∧ r.graveyard = s.graveyard ∧
      r.board.val.map TwoDeck.permanent = s.board.val.map (marked damage) ⦄ := by
  unfold Seat.mark_damage
  step with mark_loop s damage hb hids hs
  simp_all

end CombatMark
