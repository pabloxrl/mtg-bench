import InteractionPaymentPrefix

open Aeneas Aeneas.Std mtg_engine

namespace InteractionPaymentComplete
open InteractionMana InteractionPaymentChoices InteractionPaymentDomain
open InteractionPaymentCompleteness InteractionPaymentPrefix

theorem amounts_injective (p q : interaction.ManaPool) (h : amounts p = amounts q) : p = q := by
  have ha : p.amounts = q.amounts := by
    apply (Array.eq_iff _ _).mpr
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      apply UScalar.eq_of_val_eq
      have he := congrArg (fun xs : List Nat => xs[j]!) h
      simpa [amounts, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'] using he
  cases p
  cases q
  simp_all

theorem finished_prefix (pool desired : interaction.ManaPool) (cost : registry.ManaCost)
    (p : interaction.PartialPayment) (hd : Payable cost pool desired)
    (hp : Prefix cost desired 6 p) : p.remaining = 0#u16 ∧ p.payment = desired := by
  refine ⟨?_, ?_⟩
  · apply UScalar.eq_of_val_eq
    have hb := hp.2
    rw [hd.1] at hb
    change p.remaining.val = 0
    omega
  · apply amounts_injective
    apply List.ext_getElem
    · simp [amounts]
    · intro j hj hj'
      have hj6 : j < 6 := by simpa [amounts] using hj
      have he := hp.1 j hj6
      simpa only [hj6, ↓reduceIte, getElem!_pos (amounts p.payment) j hj,
        getElem!_pos (amounts desired) j hj'] using he

@[step] theorem reserve_complete (pool desired : interaction.ManaPool) (cost : registry.ManaCost)
    (reserved : interaction.ManaPool) (hg : cost.generic.val ≤ 6)
    (hv : Affordable pool reserved)
    (hz : amounts reserved = List.replicate 6 0)
    (hd : Payable cost pool desired) :
    interaction.payments_loop0 pool cost reserved 0#usize ⦃ r =>
      r.length ≤ 117649 ∧ desired ∈ r.val ⦄ := by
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
      · have hi6 : i.val < 6 := by omega
        have hav : available.val = (amounts pool)[i.val]! := by
          simp [amounts, ha, getElem!_pos, hi6]
        have hreq : required.val = InteractionMana.required cost i.val := by
          simp [InteractionMana.required, hidx, hr]
        have hmin := hd.2 i.val hi6
        have hbad : available.val < required.val := by scalar_tac
        omega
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
      have hstart : ∃ p ∈ initial.val, Prefix cost desired 0 p := by
        refine ⟨{ payment := cur, remaining := cost.generic }, ?_, ?_⟩
        · simp [hinitial, alloc.vec.Vec.new]
        · refine ⟨?_, ?_⟩
          · intro j hj
            rw [hreserved, getElem!_pos _ j (by simpa using hj)]
            simp
          · simp [genericPaid]
      step with six_kinds_reaches pool desired cost initial hinit
        (by simp [hinitial, alloc.vec.Vec.new]) hd hstart as ⟨expanded, hexp, hsize, selected, hselected, hprefix⟩
      step with complete_refines expanded (by scalar_tac) as ⟨result, hresult⟩
      refine ⟨?_, ?_⟩
      · change result.val.length ≤ 117649
        rw [hresult]
        exact (complete_bound _).trans hsize
      · rw [hresult, complete_membership]
        obtain ⟨hz, he⟩ := finished_prefix pool desired cost selected hd hprefix
        exact ⟨selected, hselected, hz, he⟩
  · refine ⟨by simp, hv, ?_⟩
    simp [hz]



@[step] theorem payments_complete (pool desired : interaction.ManaPool) (cost : registry.ManaCost)
    (hg : cost.generic.val ≤ 6) (hd : Payable cost pool desired) :
    interaction.payments pool cost ⦃ r => r.length ≤ 117649 ∧ desired ∈ r.val ⦄ := by
  unfold interaction.payments
  step with InteractionMana.empty_refines as ⟨reserved, hr⟩
  apply reserve_complete pool desired cost reserved hg
  · intro j hj
    rw [hr, getElem!_pos _ j (by simpa using hj)]
    simp only [List.getElem_replicate, Nat.zero_le]
  · exact hr
  · exact hd

/-- Exact payment-menu membership for the supported generic-cost bound. -/
theorem payments_membership_iff (pool desired : interaction.ManaPool) (cost : registry.ManaCost)
    (hg : cost.generic.val ≤ 6) :
    interaction.payments pool cost ⦃ r => desired ∈ r.val ↔ Payable cost pool desired ⦄ := by
  by_cases hd : Payable cost pool desired
  · apply WP.spec_mono (payments_complete pool desired cost hg hd)
    intro r hr
    simp [hr.2, hd]
  · apply WP.spec_mono (InteractionPaymentSoundness.payments_sound pool cost hg)
    intro r hr
    constructor
    · intro hm
      exact hr.2 desired hm
    · intro h
      exact False.elim (hd h)

end InteractionPaymentComplete
