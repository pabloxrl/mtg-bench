import InteractionPaymentConservation

open Aeneas Aeneas.Std mtg_engine

namespace InteractionPaymentMinimum
open InteractionMana InteractionPaymentChoices InteractionPaymentDomain

def Minimum (cost : registry.ManaCost) (xs : List Nat) : Prop :=
  ∀ j, j < 6 → required cost j ≤ xs[j]!

theorem allocation_minimum (cost : registry.ManaCost) (p : interaction.PartialPayment)
    (kind n : Nat) (hk : kind < 6) (hp : Minimum cost (amounts p.payment)) :
    Minimum cost (allocation p.payment.amounts p.remaining kind n).1 := by
  intro j hj
  change required cost j ≤ ((amounts p.payment).set kind ((amounts p.payment)[kind]! + n))[j]!
  rw [getElem!_pos _ j (by simpa [amounts] using hj)]
  simp only [List.getElem_set]
  by_cases he : kind = j
  · subst j
    simp only [↓reduceIte]
    exact (hp kind hk).trans (Nat.le_add_right _ _)
  · simp only [he, ↓reduceIte]
    have hjlen : j < (amounts p.payment).length := by simpa [amounts] using hj
    simpa only [getElem!_pos (amounts p.payment) j hjlen] using hp j hj

theorem expansions_minimum (cost : registry.ManaCost) (pool : interaction.ManaPool)
    (frontier : List interaction.PartialPayment) (kind : Nat) (hk : kind < 6)
    (hp : ∀ p ∈ frontier, Minimum cost (amounts p.payment)) :
    ∀ s ∈ expansions pool kind frontier, Minimum cost s.1 := by
  intro s hs
  obtain ⟨p, hm, hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp hs
  exact allocation_minimum cost p kind n hk (hp p hm)

@[step] theorem six_kinds_minimum (cost : registry.ManaCost) (pool : interaction.ManaPool)
    (frontier : alloc.vec.Vec interaction.PartialPayment)
    (hp : ∀ p ∈ frontier.val, Valid pool p) (hlen : frontier.length ≤ 1)
    (hc : ∀ p ∈ frontier.val, Minimum cost (amounts p.payment)) :
    interaction.payments_loop0_loop0 pool frontier 0#usize ⦃ r =>
      (∀ p ∈ r.val, Valid pool p) ∧ r.length ≤ 117649 ∧
      ∀ p ∈ r.val, Minimum cost (amounts p.payment) ⦄ := by
  unfold interaction.payments_loop0_loop0
  apply loop.spec_decr_nat
    (fun x => 6 - x.2.val)
    (fun x => x.2.val ≤ 6 ∧ (∀ p ∈ x.1.val, Valid pool p) ∧ x.1.length ≤ 7 ^ x.2.val ∧
      ∀ p ∈ x.1.val, Minimum cost (amounts p.payment))
  · rintro ⟨cur, kind⟩ ⟨hk, hv, hl, hcon⟩
    dsimp only at hk hv hl hcon
    unfold interaction.payments_loop0_loop0.body
    by_cases h : kind < 6#usize
    · have hkind : kind.val < 6 := by scalar_tac
      have hpow : 7 ^ kind.val ≤ 16807 := by
        have he : kind.val ≤ 5 := by omega
        exact Nat.pow_le_pow_right (by decide) he
      have hsmall : cur.length ≤ 16807 := hl.trans hpow
      simp only [h, ↓reduceIte]
      step with expand_preserves pool cur kind hkind hv (by scalar_tac) as ⟨next, hn, hlen, hsig⟩
      step
      refine ⟨by scalar_tac, hn, ?_, ?_, by scalar_tac⟩
      · rw [kind1_post, Nat.pow_succ]
        exact hlen.trans (Nat.mul_le_mul_right 7 hl)
      · intro p hp
        apply expansions_minimum cost pool cur.val kind.val hkind hcon (signature p)
        rw [← hsig]
        exact List.mem_map_of_mem hp
    · simp only [h, ↓reduceIte, WP.spec_ok]
      have he : kind.val = 6 := by scalar_tac
      exact ⟨hv, (by simpa [he] using hl), hcon⟩
  · simpa using And.intro hp (And.intro hlen hc)

theorem complete_minimum (cost : registry.ManaCost) (frontier : List interaction.PartialPayment)
    (hc : ∀ p ∈ frontier, Minimum cost (amounts p.payment)) :
    ∀ payment ∈ complete frontier, Minimum cost (amounts payment) := by
  intro payment hm
  obtain ⟨p, hp, hm⟩ := List.mem_flatMap.mp hm
  by_cases h : p.remaining = 0#u16
  · simp only [h, ↓reduceIte, List.mem_singleton] at hm
    subst payment
    exact hc p hp
  · simp [h] at hm

@[step] theorem reserve_minimum (pool : interaction.ManaPool) (cost : registry.ManaCost)
    (reserved : interaction.ManaPool) (hg : cost.generic.val ≤ 6)
    (hv : Affordable pool reserved)
    (hz : amounts reserved = List.replicate 6 0) :
    interaction.payments_loop0 pool cost reserved 0#usize ⦃ r =>
      r.length ≤ 117649 ∧ ∀ payment ∈ r.val, Affordable pool payment ∧
        Minimum cost (amounts payment) ⦄ := by
  unfold interaction.payments_loop0
  apply loop.spec_decr_nat
    (fun x => 5 - x.2.val)
    (fun x => x.2.val ≤ 5 ∧ Affordable pool x.1 ∧
      amounts x.1 = (List.range 6).map (fun j => if j < x.2.val then required cost j else 0))
  · rintro ⟨cur, i⟩ ⟨hi, hc, heq⟩
    dsimp only at hi hc heq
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
        step as ⟨nextIndex, hnextIndex⟩
        refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
        · intro j hj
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
        · have hrequired : required.val = InteractionMana.required cost i.val := by
            have hi5 : i.val < cost.symbols.val.length := by simpa using hidx
            simp [InteractionMana.required, hidx, hr]
          simp only [amounts, hu, Array.set_val_eq, List.map_set]
          change (amounts cur).set i.val required.val = _
          rw [heq, hnextIndex]
          apply List.ext_getElem
          · simp
          · intro j hj hj'
            have hj6 : j < 6 := by simpa using hj'
            simp only [List.getElem_set, List.getElem_map, List.getElem_range]
            by_cases he : i.val = j
            · subst j
              simp [hrequired]
            · have he' : j ≠ i.val := Ne.symm he
              have hiff : j < i.val + 1 ↔ j < i.val := by omega
              simp only [he, ↓reduceIte, hiff]
    · simp only [hlt, ↓reduceIte]
      step as ⟨initial, hinitial⟩
      have hinit : ∀ p ∈ initial.val, Valid pool p := by
        intro p hp
        simp [hinitial, alloc.vec.Vec.new] at hp
        subst p
        exact ⟨hg, hc⟩
      have hend : i.val = 5 := by scalar_tac
      have hreserved : amounts cur = (List.range 6).map (InteractionMana.required cost) := by
        rw [heq, hend]
        apply List.map_congr_left
        intro j hj
        by_cases hj5 : j < 5
        · simp [hj5]
        · simp [hj5, InteractionMana.required]
      have hcon : ∀ p ∈ initial.val, Minimum cost (amounts p.payment) := by
        intro p hp
        simp [hinitial, alloc.vec.Vec.new] at hp
        subst p
        intro j hj
        rw [hreserved]
        rw [getElem!_pos _ j (by simpa using hj)]
        simp
      step with six_kinds_minimum cost pool initial hinit (by simp [hinitial, alloc.vec.Vec.new]) hcon as ⟨expanded, hexp, hsize, hminimum⟩
      step with complete_refines expanded (by scalar_tac) as ⟨result, hresult⟩
      refine ⟨?_, ?_⟩
      · change result.val.length ≤ 117649
        rw [hresult]
        exact (complete_bound _).trans hsize
      · rw [hresult]
        intro payment hp
        exact ⟨complete_affordable pool expanded.val hexp payment hp,
          complete_minimum cost expanded.val hminimum payment hp⟩
  · refine ⟨by simp, hv, ?_⟩
    simp [hz]


@[step] theorem payments_minimum (pool : interaction.ManaPool) (cost : registry.ManaCost)
    (hg : cost.generic.val ≤ 6) :
    interaction.payments pool cost ⦃ r =>
      r.length ≤ 117649 ∧ ∀ payment ∈ r.val, Affordable pool payment ∧
        Minimum cost (amounts payment) ⦄ := by
  unfold interaction.payments
  step with InteractionMana.empty_refines as ⟨reserved, hr⟩
  apply reserve_minimum pool cost reserved hg
  · intro j hj
    rw [hr, getElem!_pos _ j (by simpa using hj)]
    simp only [List.getElem_replicate, Nat.zero_le]
  · exact hr

end InteractionPaymentMinimum
