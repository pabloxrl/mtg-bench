import OpeningActions

open Aeneas Aeneas.Std mtg_engine

namespace OpeningRound
open Opening Mulligan

deriving instance DecidableEq for MulliganDeclaration

/-- London redraw: return the entire hand, shuffle the 40 cards, draw seven.
    Card identity is conserved; no probabilistic distribution is assumed. -/
def Redrawn (before after : Seat) : Prop :=
  after.life = before.life ∧ after.graveyard = before.graveyard ∧ after.board = before.board ∧
  after.hand.length = 7 ∧ after.library.length = 33 ∧
  (after.hand.val ++ after.library.val).Perm (before.hand.val ++ before.library.val)

def Resolved (d : Option MulliganDeclaration) (s : Seat) (k : Bool) (m b : U8)
    (s' : Seat) (k' : Bool) (m' b' : U8) : Prop :=
  if d = some .Mulligan then
    Redrawn s s' ∧ k' = k ∧ m'.val = m.val + 1 ∧ b' = m'
  else s' = s ∧ k' = true ∧ m' = m ∧ b' = b

@[simp] theorem is_mulligan_refines (d : Option MulliganDeclaration) :
    is_mulligan d = .ok (decide (d = some .Mulligan)) := by
  cases d with
  | none => rfl
  | some d => cases d <;> simp [is_mulligan,
      MulliganDeclaration.Insts.CoreCmpPartialEqMulliganDeclaration.eq,
      MulliganDeclaration.read_discriminant]

theorem round_body_spec
    (decl : Array (Option MulliganDeclaration) 2#usize) (seats : Array Seat 2#usize)
    (rng : U64) (kept : Array Bool 2#usize) (counts bottom : Array U8 2#usize)
    (j : Usize) (hj : j.val < 2)
    (hs : ((seats.val[j.val]'(by scalar_tac))).hand.length + ((seats.val[j.val]'(by scalar_tac))).library.length = 40)
    (hm : (decl.val[j.val]'(by scalar_tac)) = some .Mulligan → ((counts.val[j.val]'(by scalar_tac))).val < 7) :
    Game.apply_loop0.body decl seats rng kept counts bottom j ⦃ r =>
      ∃ ss rr kk mm bb jj, r = .cont (ss, rr, kk, mm, bb, jj) ∧ jj.val = j.val + 1 ∧
        Resolved (decl.val[j.val]'(by scalar_tac)) (seats.val[j.val]'(by scalar_tac)) (kept.val[j.val]'(by scalar_tac))
          (counts.val[j.val]'(by scalar_tac)) (bottom.val[j.val]'(by scalar_tac))
          (ss.val[j.val]'(by scalar_tac)) (kk.val[j.val]'(by scalar_tac)) (mm.val[j.val]'(by scalar_tac)) (bb.val[j.val]'(by scalar_tac)) ∧
        ∀ p : Fin 2, p.val ≠ j.val →
          (ss.val[p.val]'(by scalar_tac)) = (seats.val[p.val]'(by scalar_tac)) ∧
          (kk.val[p.val]'(by scalar_tac)) = (kept.val[p.val]'(by scalar_tac)) ∧
          (mm.val[p.val]'(by scalar_tac)) = (counts.val[p.val]'(by scalar_tac)) ∧
          (bb.val[p.val]'(by scalar_tac)) = (bottom.val[p.val]'(by scalar_tac)) ⦄ := by
  unfold Game.apply_loop0.body
  have hc : j < 2#usize := by scalar_tac
  simp only [hc, ↓reduceIte]
  step
  subst o
  rw [is_mulligan_refines]
  simp only [bind_ok, Bool.decide_coe]
  split_ifs with hd
  · have hcount := hm (of_decide_eq_true hd)
    step
    step
    step
    step
    step
    have hv : v.val.length = 40 := by
      rw [i3_post1, List.length_append, s_post]
      change ((seats.val[j.val]'(by scalar_tac)).hand.val.length + (seats.val[j.val]'(by scalar_tac)).library.val.length) = 40 at hs
      omega
    simp only [alloc.vec.Vec.deref_mut, lift, bind_ok]
    step as ⟨shuffled, rng', hperm⟩
    · change v.val.length ≤ 40; omega
    · have hsh : shuffled.val.length = 40 := by
        have hh := hperm.length_eq
        change shuffled.val.length = v.val.length at hh
        omega
      step
      all_goals try (change 7 ≤ shuffled.val.length; omega)
      all_goals try (change shuffled.val.length ≤ 40; omega)
      step
      step
      step
      have hlen : v5.length = 33 := by
        have hl := congrArg List.length v4_post1
        simp only [List.length_append, List.length_reverse] at hl
        change v5.val.length + v4.val.length = shuffled.val.length at hl
        change v4.val.length = 7 at v4_post
        change v5.val.length = 33
        omega
      have hcards : (v4.val ++ v5.val).Perm (s.hand.val ++ s.library.val) := by
        change v5.val ++ v4.val.reverse = shuffled.val at v4_post1
        change shuffled.val.Perm v.val at hperm
        have hp : (v4.val ++ v5.val).Perm shuffled.val := by
          rw [← v4_post1]
          exact List.perm_append_comm.trans
            (List.Perm.append_left _ (List.reverse_perm _).symm)
        have h := hp.trans hperm
        rw [i3_post1] at h
        exact h.trans List.perm_append_comm
      refine ⟨_, _, _, _, _, _, rfl, j1_post, ?_, ?_⟩
      · simp_all [Resolved, Redrawn, Array.set_val_eq]
      · intro p hp
        simp_all [Array.set_val_eq, Ne.symm hp]
  · step
    step
    refine ⟨_, _, _, _, _, _, rfl, j1_post, ?_, ?_⟩
    · simp_all [Resolved, Array.set_val_eq]
    · intro p hp
      simp_all [Array.set_val_eq, Ne.symm hp]

def get {α} (a : Array α 2#usize) (p : Fin 2) : α := a.val[p.val]'(by scalar_tac)
def SameAt (s s' : Array Seat 2#usize) (k k' : Array Bool 2#usize)
    (m m' b b' : Array U8 2#usize) (p : Fin 2) : Prop :=
  get s' p = get s p ∧ get k' p = get k p ∧ get m' p = get m p ∧ get b' p = get b p

theorem round_spec
    (decl : Array (Option MulliganDeclaration) 2#usize) (seats : Array Seat 2#usize)
    (rng : U64) (kept : Array Bool 2#usize) (counts bottom : Array U8 2#usize)
    (hs : ∀ p, (get seats p).hand.length + (get seats p).library.length = 40)
    (hm : ∀ p, get decl p = some .Mulligan → (get counts p).val < 7) :
    Game.apply_loop0 seats rng kept decl counts bottom 0#usize ⦃ r =>
      ∀ p, Resolved (get decl p) (get seats p) (get kept p) (get counts p) (get bottom p)
        (get r.1 p) (get r.2.2.1 p) (get r.2.2.2.1 p) (get r.2.2.2.2 p) ⦄ := by
  unfold Game.apply_loop0
  apply loop.spec_decr_nat
    (fun x => 2 - x.2.2.2.2.2.val)
    (fun x => let (ss, _, kk, mm, bb, j) := x
      j.val ≤ 2 ∧
      (∀ p : Fin 2, p.val < j.val →
        Resolved (get decl p) (get seats p) (get kept p) (get counts p) (get bottom p)
          (get ss p) (get kk p) (get mm p) (get bb p)) ∧
      (∀ p : Fin 2, j.val ≤ p.val → SameAt seats ss kept kk counts mm bottom bb p))
  · rintro ⟨ss, rr, kk, mm, bb, j⟩ ⟨hj, hdone, hsame⟩
    try dsimp only at hj hdone hsame
    by_cases hlt : j.val < 2
    · let q : Fin 2 := ⟨j.val, hlt⟩
      have hq := hsame q (by exact le_refl _)
      rcases hq with ⟨hqs, hqk, hqm, hqb⟩
      have hs' : (get ss q).hand.length + (get ss q).library.length = 40 := by rw [hqs]; exact hs q
      have hm' : get decl q = some .Mulligan → (get mm q).val < 7 := by rw [hqm]; exact hm q
      apply WP.spec_mono (round_body_spec decl ss rr kk mm bb j hlt hs' hm')
      rintro r ⟨ss', rr', kk', mm', bb', j', rfl, hj', hresolved, hother⟩
      dsimp only
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · intro p hp
        by_cases he : p.val = j.val
        · have pe : p = q := Fin.ext he
          subst p
          change Resolved (get decl q) (get ss q) (get kk q) (get mm q) (get bb q)
            (get ss' q) (get kk' q) (get mm' q) (get bb' q) at hresolved
          simpa only [hqs, hqk, hqm, hqb] using hresolved
        · have hpj : p.val < j.val := by omega
          have hold := hdone p hpj
          rcases hother p he with ⟨hss, hkk, hmm, hbb⟩
          change get ss' p = get ss p at hss
          change get kk' p = get kk p at hkk
          change get mm' p = get mm p at hmm
          change get bb' p = get bb p at hbb
          simpa only [hss, hkk, hmm, hbb] using hold
      · intro p hp
        have he : p.val ≠ j.val := by omega
        rcases hother p he with ⟨hss, hkk, hmm, hbb⟩
        have hold := hsame p (by omega)
        unfold SameAt at hold ⊢
        simpa only [get, hss, hkk, hmm, hbb] using hold
    · have hnot : ¬ j < 2#usize := by scalar_tac
      simp only [Game.apply_loop0.body, hnot, ↓reduceIte, WP.spec_ok]
      intro p
      exact hdone p (by have := p.isLt; omega)
  · simp [SameAt]

theorem round1_same (seats : Array Seat 2#usize) (rng : U64) (kept : Array Bool 2#usize)
    (decl : Array (Option MulliganDeclaration) 2#usize) (counts bottom : Array U8 2#usize)
    (j : Usize) :
    Game.apply_loop1 seats rng kept decl counts bottom j =
      Game.apply_loop0 seats rng kept decl counts bottom j := by
  rfl

end OpeningRound
