import InteractionPaymentFilter

open Aeneas Aeneas.Std mtg_engine

namespace InteractionPaymentBudget
open InteractionMana InteractionPaymentChoices InteractionPaymentDomain InteractionPaymentConservation

@[step] theorem reserve_budget (pool : interaction.ManaPool) (cost : registry.ManaCost)
    (reserved : interaction.ManaPool) (hg : cost.generic.val ≤ 6)
    (hv : Affordable pool reserved)
    (hz : amounts reserved = List.replicate 6 0) :
    interaction.payments_loop0 pool cost reserved 0#usize ⦃ r =>
      r.length ≤ 117649 ∧ ∀ payment ∈ r.val, Affordable pool payment ∧
        (amounts payment).sum = ((List.range 6).map (required cost)).sum + cost.generic.val ⦄ := by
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
      have hcon : ∀ p ∈ initial.val, (amounts p.payment).sum + p.remaining.val =
          ((List.range 6).map (InteractionMana.required cost)).sum + cost.generic.val := by
        intro p hp
        simp [hinitial, alloc.vec.Vec.new] at hp
        subst p
        simp [hreserved]
      step with six_kinds_conserve pool initial hinit (by simp [hinitial, alloc.vec.Vec.new]) _ hcon as ⟨expanded, hexp, hsize, hbudget⟩
      step with complete_refines expanded (by scalar_tac) as ⟨result, hresult⟩
      refine ⟨?_, ?_⟩
      · change result.val.length ≤ 117649
        rw [hresult]
        exact (complete_bound _).trans hsize
      · rw [hresult]
        intro payment hp
        exact ⟨complete_affordable pool expanded.val hexp payment hp,
          complete_conserves expanded.val _ hbudget payment hp⟩
  · refine ⟨by simp, hv, ?_⟩
    simp [hz]


/-- Actual payment enumeration starts from an empty reservation and every
    emitted candidate spends exactly the full colored-plus-generic cost. -/
@[step] theorem payments_budget (pool : interaction.ManaPool) (cost : registry.ManaCost)
    (hg : cost.generic.val ≤ 6) :
    interaction.payments pool cost ⦃ r =>
      r.length ≤ 117649 ∧ ∀ payment ∈ r.val, Affordable pool payment ∧
        (amounts payment).sum = ((List.range 6).map (required cost)).sum + cost.generic.val ⦄ := by
  unfold interaction.payments
  step with InteractionMana.empty_refines as ⟨reserved, hr⟩
  apply reserve_budget pool cost reserved hg
  · intro j hj
    rw [hr, getElem!_pos _ j (by simpa using hj)]
    simp only [List.getElem_replicate, Nat.zero_le]
  · exact hr

end InteractionPaymentBudget
