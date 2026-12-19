import InteractionPaymentChoices

open Aeneas Aeneas.Std mtg_engine

namespace InteractionPaymentDomain
open InteractionMana InteractionPaymentChoices

def Valid (pool : interaction.ManaPool) (p : interaction.PartialPayment) : Prop :=
  p.remaining.val ≤ 6 ∧ ∀ j, j < 6 → (amounts p.payment)[j]! ≤ (amounts pool)[j]!

def ValidSignature (pool : interaction.ManaPool) (s : List Nat × Nat) : Prop :=
  s.1.length = 6 ∧ s.2 ≤ 6 ∧ ∀ j, j < 6 → s.1[j]! ≤ (amounts pool)[j]!

@[simp] theorem signature_valid (pool : interaction.ManaPool) (p : interaction.PartialPayment) :
    ValidSignature pool (signature p) ↔ Valid pool p := by
  simp [ValidSignature, Valid, signature, amounts]

theorem allocation_valid (pool : interaction.ManaPool) (p : interaction.PartialPayment)
    (kind n : Nat) (hk : kind < 6) (hp : Valid pool p)
    (hn : n ≤ allocationLimit pool p kind) :
    ValidSignature pool (allocation p.payment.amounts p.remaining kind n) := by
  have hlen : (amounts p.payment).length = 6 := by simp [amounts]
  have hnrem : n ≤ p.remaining.val := hn.trans (Nat.min_le_right _ _)
  have hnavail : n ≤ (amounts pool)[kind]! - (amounts p.payment)[kind]! :=
    hn.trans (Nat.min_le_left _ _)
  change (List.set (amounts p.payment) kind ((amounts p.payment)[kind]! + n)).length = 6 ∧
    p.remaining.val - n ≤ 6 ∧
    ∀ j, j < 6 → (List.set (amounts p.payment) kind ((amounts p.payment)[kind]! + n))[j]! ≤ (amounts pool)[j]!
  refine ⟨by simpa using hlen, by have := hp.1; omega, ?_⟩
  intro j hj
  have hget : (List.set (amounts p.payment) kind ((amounts p.payment)[kind]! + n))[j]! =
      if kind = j then (amounts p.payment)[kind]! + n else (amounts p.payment)[j]! := by
    rw [getElem!_pos _ j (by simpa [hlen] using hj), getElem!_pos _ j (by simpa [hlen] using hj)]
    simp only [List.getElem_set]
  rw [hget]
  by_cases he : kind = j
  · subst j
    simp only [↓reduceIte]
    have := hp.2 kind hk
    omega
  · simp only [he, ↓reduceIte]
    exact hp.2 j hj

theorem expansions_valid (pool : interaction.ManaPool) (kind : Nat)
    (frontier : List interaction.PartialPayment) (hk : kind < 6)
    (hp : ∀ p ∈ frontier, Valid pool p) :
    ∀ s ∈ expansions pool kind frontier, ValidSignature pool s := by
  intro s hs
  obtain ⟨p, hpMem, hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hs
  have hnle : n ≤ allocationLimit pool p kind := by
    have := List.mem_range.mp hn
    omega
  exact allocation_valid pool p kind n hk (hp p hpMem) hnle

theorem expansions_small (pool : interaction.ManaPool) (kind : Nat)
    (frontier : List interaction.PartialPayment)
    (hp : ∀ p ∈ frontier, Valid pool p) :
    (expansions pool kind frontier).length ≤ frontier.length * 7 := by
  induction frontier with
  | nil => simp [expansions]
  | cons p ps ih =>
    have hlim : allocationLimit pool p kind ≤ 6 :=
      (Nat.min_le_right _ _).trans (hp p (by simp)).1
    have htail := ih (by intro p hpMem; exact hp p (by simp [hpMem]))
    simp only [expansions, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range, List.length_cons] at *
    omega

@[step] theorem expand_preserves (pool : interaction.ManaPool)
    (frontier : alloc.vec.Vec interaction.PartialPayment) (kind : Usize)
    (hk : kind.val < 6) (hp : ∀ p ∈ frontier.val, Valid pool p)
    (hcap : frontier.length * 65536 < Usize.max) :
    interaction.expand_kind pool frontier kind ⦃ r =>
      (∀ p ∈ r.val, Valid pool p) ∧ r.length ≤ frontier.length * 7 ∧
      r.val.map signature = expansions pool kind.val frontier.val ⦄ := by
  apply WP.spec_mono (expand_refines pool frontier kind hk (by intro p hm; exact (hp p hm).2 kind.val hk) hcap)
  intro r hr
  refine ⟨?_, ?_, hr⟩
  · intro p hm
    have hsig : signature p ∈ expansions pool kind.val frontier.val := by
      rw [← hr]
      exact List.mem_map_of_mem hm
    exact (signature_valid pool p).mp (expansions_valid pool kind.val frontier.val hk hp _ hsig)
  · have hlen := congrArg List.length hr
    simp only [List.length_map] at hlen
    change r.val.length ≤ frontier.val.length * 7
    rw [hlen]
    exact expansions_small pool kind.val frontier.val hp

/-- Six-kind enumeration remains affordable and bounded for supported costs
    of at most six generic mana. This proves termination/capacity of the actual
    nested runtime loop; completeness of payments is a separate statement. -/
@[step] theorem six_kinds (pool : interaction.ManaPool)
    (frontier : alloc.vec.Vec interaction.PartialPayment)
    (hp : ∀ p ∈ frontier.val, Valid pool p) (hlen : frontier.length ≤ 1) :
    interaction.payments_loop0_loop0 pool frontier 0#usize ⦃ r =>
      (∀ p ∈ r.val, Valid pool p) ∧ r.length ≤ 117649 ⦄ := by
  unfold interaction.payments_loop0_loop0
  apply loop.spec_decr_nat
    (fun x => 6 - x.2.val)
    (fun x => x.2.val ≤ 6 ∧ (∀ p ∈ x.1.val, Valid pool p) ∧ x.1.length ≤ 7 ^ x.2.val)
  · rintro ⟨cur, kind⟩ ⟨hk, hv, hl⟩
    dsimp only at hk hv hl
    unfold interaction.payments_loop0_loop0.body
    by_cases h : kind < 6#usize
    · have hkind : kind.val < 6 := by scalar_tac
      have hpow : 7 ^ kind.val ≤ 16807 := by
        have he : kind.val ≤ 5 := by omega
        exact Nat.pow_le_pow_right (by decide) he
      have hsmall : cur.length ≤ 16807 := hl.trans hpow
      simp only [h, ↓reduceIte]
      step with expand_preserves pool cur kind hkind hv (by scalar_tac) as ⟨next, hn, hlen, _⟩
      step
      refine ⟨by scalar_tac, hn, ?_, by scalar_tac⟩
      rw [kind1_post, Nat.pow_succ]
      exact hlen.trans (Nat.mul_le_mul_right 7 hl)
    · simp only [h, ↓reduceIte, WP.spec_ok]
      have he : kind.val = 6 := by scalar_tac
      exact ⟨hv, by simpa [he] using hl⟩
  · simpa using And.intro hp hlen

def Affordable (pool payment : interaction.ManaPool) : Prop :=
  ∀ j, j < 6 → (amounts payment)[j]! ≤ (amounts pool)[j]!

theorem complete_affordable (pool : interaction.ManaPool) (frontier : List interaction.PartialPayment)
    (hv : ∀ p ∈ frontier, Valid pool p) :
    ∀ payment ∈ complete frontier, Affordable pool payment := by
  intro payment hm
  obtain ⟨p, hp, hm⟩ := List.mem_flatMap.mp hm
  by_cases h : p.remaining = 0#u16
  · simp only [h, ↓reduceIte, List.mem_singleton] at hm
    subst payment
    exact (hv p hp).2
  · simp [h] at hm

@[step] theorem reserve_total (pool : interaction.ManaPool) (cost : registry.ManaCost)
    (reserved : interaction.ManaPool) (hg : cost.generic.val ≤ 6)
    (hv : Affordable pool reserved) :
    interaction.payments_loop0 pool cost reserved 0#usize ⦃ r =>
      r.length ≤ 117649 ∧ ∀ payment ∈ r.val, Affordable pool payment ⦄ := by
  unfold interaction.payments_loop0
  apply loop.spec_decr_nat
    (fun x => 5 - x.2.val)
    (fun x => x.2.val ≤ 5 ∧ Affordable pool x.1)
  · rintro ⟨cur, i⟩ ⟨hi, hc⟩
    dsimp only at hi hc
    unfold interaction.payments_loop0.body
    by_cases hlt : i < 5#usize
    · have hidx : i.val < 5 := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨available, ha⟩
      step as ⟨required, hr⟩
      by_cases h : available < required
      · simp only [h, ↓reduceIte, WP.spec_ok]
        simp [alloc.vec.Vec.new]
      · simp only [h, ↓reduceIte]
        step as ⟨updated, hu⟩
        step
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        intro j hj
        have hlen : (amounts cur).length = 6 := by simp [amounts]
        have hget : (amounts {amounts := updated})[j]! =
            if i.val = j then required.val else (amounts cur)[j]! := by
          simp only [amounts, hu, Array.set_val_eq, List.map_set]
          rw [getElem!_pos _ j (by simpa using hj), getElem!_pos _ j (by simpa using hj)]
          simp only [List.getElem_set]
        rw [hget]
        by_cases he : i.val = j
        · subst j
          simp only [↓reduceIte]
          have hav : available.val = (amounts pool)[i.val]! := by
            have hi6 : i.val < pool.amounts.val.length := by simp; omega
            simp [amounts, ha, List.getElem?_eq_getElem hi6]
          scalar_tac
        · simp only [he, ↓reduceIte]
          exact hc j hj
    · simp only [hlt, ↓reduceIte]
      step as ⟨initial, hinitial⟩
      have hinit : ∀ p ∈ initial.val, Valid pool p := by
        intro p hp
        simp [hinitial, alloc.vec.Vec.new] at hp
        subst p
        exact ⟨hg, hc⟩
      step with six_kinds pool initial hinit (by simp [hinitial, alloc.vec.Vec.new]) as ⟨expanded, hexp, hsize⟩
      step with complete_refines expanded (by scalar_tac) as ⟨result, hresult⟩
      refine ⟨?_, ?_⟩
      · change result.val.length ≤ 117649
        rw [hresult]
        exact (complete_bound _).trans hsize
      · rw [hresult]
        exact complete_affordable pool expanded.val hexp
  · simpa using hv

/-- Actual payment enumeration terminates with bounded affordable results for
    every representable pool and every supported generic-cost bound. -/
@[step] theorem payments_total (pool : interaction.ManaPool) (cost : registry.ManaCost)
    (hg : cost.generic.val ≤ 6) :
    interaction.payments pool cost ⦃ r =>
      r.length ≤ 117649 ∧ ∀ payment ∈ r.val, Affordable pool payment ⦄ := by
  unfold interaction.payments
  step with InteractionMana.empty_refines as ⟨reserved, hr⟩
  apply reserve_total pool cost reserved hg
  intro j hj
  rw [hr, getElem!_pos _ j (by simpa using hj)]
  simp only [List.getElem_replicate, Nat.zero_le]

end InteractionPaymentDomain
