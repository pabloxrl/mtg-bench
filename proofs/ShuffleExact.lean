import Opening

open Aeneas Aeneas.Std mtg_engine
namespace ShuffleExact
open Opening

/-- Unsigned wrapping rejection threshold, expressed in natural arithmetic. -/
def threshold (n : Nat) : U64 := ⟨BitVec.ofNat 64 ((2^64 - n) % n)⟩

def exchange (xs : List cards.Card) (a b : Nat) : List cards.Card :=
  (xs.set a xs[b]!).set b xs[a]!

/-- Independent, structurally recursive Fisher–Yates semantics. The pair carries
    the exact ordered pile and generator state, including rejected draws. -/
def run (xs : List cards.Card) (rng : U64) : Nat → List cards.Card × U64
  | 0 => (xs, rng)
  | 1 => (xs, rng)
  | n + 2 =>
    let (rng', r) := sample rng (threshold (n + 2))
    run (exchange xs (n + 1) (r.val % (n + 2))) rng' (n + 1)

def shuffle (xs : List cards.Card) (rng : U64) := run xs rng xs.length

theorem swap_exact (pile : Slice cards.Card) (a b : Usize)
    (ha : a.val < pile.length) (hb : b.val < pile.length) :
    core.slice.Slice.swap pile a b ⦃ p => p.val = exchange pile.val a.val b.val ⦄ := by
  unfold core.slice.Slice.swap
  step
  step
  step
  step
  subst_vars
  simp [exchange, Slice.set_val_eq, getElem!_pos, ha, hb]

theorem body_exact (pile : Slice cards.Card) (rng : U64) (i : Usize)
    (hi : i.val ≤ pile.length) (hlen : pile.length ≤ 40) (hpos : 1 < i.val) :
    shuffle_loop0.body pile rng i ⦃ r =>
      ∃ pile' rng' i', r = .cont (pile', rng', i') ∧
        pile'.val = exchange pile.val (i.val - 1) ((sample rng (threshold i.val)).2.val % i.val) ∧
        rng' = (sample rng (threshold i.val)).1 ∧ i'.val + 1 = i.val ⦄ := by
  unfold shuffle_loop0.body
  have hc : i > 1#usize := by scalar_tac
  simp only [hc, ↓reduceIte]
  step
  step
  step with UScalar.cast_inBounds_spec
  step
  step
  step
  step
  step with UScalar.cast_inBounds_spec
  step with swap_exact
  all_goals first | scalar_tac | skip
  have hn : n.val = i.val := by omega
  have hw : i3.val = 2^64 - i.val := by
    rw [i3_post, core.num.U64.wrapping_sub_val_eq]
    norm_num [U64.size, U64.numBits]
    rw [hn]
    apply Nat.mod_eq_of_lt
    omega
  have hm : (2^64 - i.val) % i.val < 2^64 := by
    have := Nat.mod_lt (2^64 - i.val) (by omega : 0 < i.val)
    omega
  have ht : threshold = ShuffleExact.threshold i.val := by
    apply UScalar.eq_of_val_eq
    rw [threshold_post, hw, hn]
    change (2^64 - i.val) % i.val = ((2^64 - i.val) % i.val) % 2^64
    exact (Nat.mod_eq_of_lt hm).symm
  have he := rng1_post
  rw [ht] at he
  have hrng := congrArg Prod.fst he
  have hr : r = (sample rng (ShuffleExact.threshold i.val)).2 := congrArg Prod.snd he
  refine ⟨pile1, rng1, i1, rfl, ?_, hrng, by omega⟩
  simpa only [i1_post, i5_post, i4_post, hn, hr] using pile1_post

theorem run_step (xs : List cards.Card) (rng : U64) (n : Nat) (hn : 1 < n) :
    run xs rng n = run (exchange xs (n-1) ((sample rng (threshold n)).2.val % n))
      (sample rng (threshold n)).1 (n-1) := by
  cases n with
  | zero => omega
  | succ n => cases n with
    | zero => omega
    | succ n => rfl

theorem loop_exact (pile : Slice cards.Card) (rng : U64) (i : Usize)
    (hi : i.val ≤ pile.length) (hlen : pile.length ≤ 40) :
    shuffle_loop0 pile rng i ⦃ r =>
      r.1.val.Perm pile.val ∧ (r.1.val, r.2) = run pile.val rng i.val ⦄ := by
  unfold shuffle_loop0
  apply loop.spec_decr_nat
    (fun x => x.2.2.val)
    (fun x => run x.1.val x.2.1 x.2.2.val = run pile.val rng i.val ∧
      x.1.val.Perm pile.val ∧ x.2.2.val ≤ x.1.length)
  · rintro ⟨p, s, j⟩ ⟨he, hp, hj⟩
    dsimp only at he hp hj
    have hpLen : p.length = pile.length := hp.length_eq
    by_cases h : 1 < j.val
    · apply WP.spec_mono (WP.spec_and (body_exact p s j hj (by omega) h)
        (shuffle_body_spec p s j hj (by omega) h))
      rintro r ⟨⟨p', s', j', rfl, hex, hs, hj'⟩, ⟨p'', s'', j'', hc, hperm, _⟩⟩
      cases hc
      dsimp only
      refine ⟨⟨?_, hperm.trans hp, ?_⟩, by omega⟩
      · rw [hex, hs, show j'.val = j.val - 1 by omega, ← run_step _ _ _ h]
        exact he
      · have : p'.length = p.length := hperm.length_eq
        omega
    · have hnot : ¬ j > 1#usize := by scalar_tac
      simp only [shuffle_loop0.body, hnot, ↓reduceIte, WP.spec_ok]
      refine ⟨hp, ?_⟩
      have hj01 : j.val = 0 ∨ j.val = 1 := by omega
      rcases hj01 with hz | hz <;> simpa only [hz, run] using he
  · exact ⟨rfl, List.Perm.refl _, hi⟩

@[step] theorem shuffle_exact (pile : Slice cards.Card) (rng : U64) (hlen : pile.length ≤ 40) :
    mtg_engine.shuffle pile rng ⦃ r =>
      r.1.val.Perm pile.val ∧ (r.1.val, r.2) = shuffle pile.val rng ⦄ := by
  exact loop_exact pile rng (Slice.len pile) (by simp) hlen

end ShuffleExact
