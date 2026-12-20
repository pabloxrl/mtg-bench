import InteractionPaymentDomain

open Aeneas Aeneas.Std mtg_engine

namespace InteractionPaymentOrder
open InteractionMana InteractionPaymentChoices InteractionPaymentDomain

/-- Independent natural-number enumeration, preserving source and quantity order. -/
def expand (available : List Nat) (kind : Nat) (frontier : List (List Nat × Nat)) :
    List (List Nat × Nat) :=
  frontier.flatMap (fun p =>
    (List.range (min (available[kind]! - p.1[kind]!) p.2 + 1)).map
      (fun n => (p.1.set kind (p.1[kind]! + n), p.2 - n)))

def enumerate (available : List Nat) (initial : List (List Nat × Nat)) : Nat → List (List Nat × Nat)
  | 0 => initial
  | n+1 => expand available n (enumerate available initial n)

def completed (frontier : List (List Nat × Nat)) : List (List Nat) :=
  frontier.flatMap (fun p => if p.2 = 0 then [p.1] else [])

theorem expand_signatures (pool : interaction.ManaPool) (kind : Nat)
    (frontier : List interaction.PartialPayment) :
    expansions pool kind frontier = expand (amounts pool) kind (frontier.map signature) := by
  simp only [expand, List.flatMap_map]
  rfl

theorem complete_signatures (frontier : List interaction.PartialPayment) :
    (complete frontier).map amounts = completed (frontier.map signature) := by
  induction frontier with
  | nil => simp [complete, completed]
  | cons p ps ih =>
    have zero : p.remaining = 0#u16 ↔ p.remaining.val = 0 := by scalar_tac
    simp only [complete, List.flatMap_cons, List.map_append, List.map_cons,
      completed, signature, zero] at *
    split <;> simp_all

/-- Every frontier position is matched, rather than only its membership set. -/
@[step] theorem six_kinds_order (pool : interaction.ManaPool)
    (frontier : alloc.vec.Vec interaction.PartialPayment)
    (hp : ∀ p ∈ frontier.val, Valid pool p) (hlen : frontier.length ≤ 1) :
    interaction.payments_loop0_loop0 pool frontier 0#usize ⦃ r =>
      (∀ p ∈ r.val, Valid pool p) ∧ r.length ≤ 117649 ∧
      r.val.map signature = enumerate (amounts pool) (frontier.val.map signature) 6 ⦄ := by
  unfold interaction.payments_loop0_loop0
  apply loop.spec_decr_nat
    (fun x => 6 - x.2.val)
    (fun x => x.2.val ≤ 6 ∧ (∀ p ∈ x.1.val, Valid pool p) ∧ x.1.length ≤ 7 ^ x.2.val ∧
      x.1.val.map signature = enumerate (amounts pool) (frontier.val.map signature) x.2.val)
  · rintro ⟨cur, kind⟩ ⟨hk, hv, hl, order⟩
    dsimp only at hk hv hl order
    unfold interaction.payments_loop0_loop0.body
    by_cases h : kind < 6#usize
    · have hkind : kind.val < 6 := by scalar_tac
      have hpow : 7 ^ kind.val ≤ 16807 := by
        have bound : kind.val ≤ 5 := by omega
        exact Nat.pow_le_pow_right (by decide) bound
      have hsmall : cur.length ≤ 16807 := hl.trans hpow
      simp only [h, ↓reduceIte]
      step with expand_preserves pool cur kind hkind hv (by scalar_tac) as ⟨next, hn, hlen, hsig⟩
      step
      refine ⟨by scalar_tac, hn, ?_, ?_, by scalar_tac⟩
      · rw [kind1_post, Nat.pow_succ]
        exact hlen.trans (Nat.mul_le_mul_right 7 hl)
      · rw [kind1_post, enumerate, hsig, expand_signatures, order]
    · simp only [h, ↓reduceIte, WP.spec_ok]
      have he : kind.val = 6 := by scalar_tac
      exact ⟨hv, by simpa [he] using hl, by simpa [he] using order⟩
  · refine ⟨by simp, hp, by simpa using hlen, rfl⟩


/-- Colored requirements are reserved first; generic choices retain six-kind
    breadth-first enumeration order and the completion filter's order. -/
noncomputable def payments (available : List Nat) (cost : registry.ManaCost) : List (List Nat) := by
  classical
  exact if ∀ j, j < 5 → required cost j ≤ available[j]! then
    completed (enumerate available [((List.range 6).map (required cost), cost.generic.val)] 6)
  else []

@[step] theorem reserve_order (pool : interaction.ManaPool) (cost : registry.ManaCost)
    (reserved : interaction.ManaPool) (hg : cost.generic.val ≤ 6)
    (hv : Affordable pool reserved)
    (hz : amounts reserved = List.replicate 6 0) :
    interaction.payments_loop0 pool cost reserved 0#usize ⦃ r =>
      r.val.map amounts = payments (amounts pool) cost ⦄ := by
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
        have unavailable : ¬∀ j, j < 5 → InteractionMana.required cost j ≤ (amounts pool)[j]! := by
          intro all
          have need := all i.val hidx
          have hav : available.val = (amounts pool)[i.val]! := by
            have hi6 : i.val < pool.amounts.val.length := by simp; omega
            simp [amounts, ha, List.getElem?_eq_getElem hi6]
          have hreq : required.val = InteractionMana.required cost i.val := by
            simp [InteractionMana.required, hidx, hr]
          scalar_tac
        rw [payments, if_neg unavailable]
        rfl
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
      have allowed : ∀ j, j < 5 → InteractionMana.required cost j ≤ (amounts pool)[j]! := by
        intro j hj
        have bound := hc j (by omega)
        rw [hreserved] at bound
        simpa [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, show j < 6 by omega] using bound
      step with six_kinds_order pool initial hinit (by simp [hinitial, alloc.vec.Vec.new]) as ⟨expanded, hexp, hsize, order⟩
      step with complete_refines expanded (by scalar_tac) as ⟨result, hresult⟩
      rw [hresult, complete_signatures, order, payments, if_pos allowed]
      simp [hinitial, alloc.vec.Vec.new, signature, hreserved]
  · refine ⟨by simp, hv, ?_⟩
    simp [hz]


@[step] theorem payments_order (pool : interaction.ManaPool) (cost : registry.ManaCost)
    (hg : cost.generic.val ≤ 6) :
    interaction.payments pool cost ⦃ r => r.val.map amounts = payments (amounts pool) cost ⦄ := by
  unfold interaction.payments
  step with InteractionMana.empty_refines as ⟨reserved, hr⟩
  apply reserve_order pool cost reserved hg
  · intro j hj
    rw [hr, getElem!_pos _ j (by simpa using hj)]
    simp only [List.getElem_replicate, Nat.zero_le]
  · exact hr


/-- A total representation bridge. Runtime pool quantities are already bounded,
    so the cap has no effect on a value obtained from an actual pool. -/
def quantity (n : Nat) : U16 := U16.ofNat (min n 65535) (by scalar_tac)

def decode (xs : List Nat) : interaction.ManaPool :=
  {amounts := Array.from ((List.range 6).map (fun j => quantity xs[j]!)) (by simp)}

@[simp] theorem decode_amounts (pool : interaction.ManaPool) : decode (amounts pool) = pool := by
  cases pool with
  | mk a =>
    unfold decode
    congr 1
    apply (Array.eq_iff _ _).mpr
    apply List.ext_getElem
    · simp [decode, Array.from_val]
    · intro j hj hj'
      simp only [decode, Array.from_val, List.getElem_map, List.getElem_range]
      apply UScalar.eq_of_val_eq
      have hbound : a.val[j].val ≤ 65535 := by scalar_tac
      simp [quantity, amounts, List.getElem?_eq_getElem hj', hbound]

@[step] theorem payments_exact_order (pool : interaction.ManaPool) (cost : registry.ManaCost)
    (hg : cost.generic.val ≤ 6) :
    interaction.payments pool cost ⦃ r =>
      r.val = (payments (amounts pool) cost).map decode ⦄ := by
  apply WP.spec_mono (payments_order pool cost hg)
  intro r order
  have mapped := congrArg (List.map decode) order
  simpa [List.map_map, Function.comp_def] using mapped

end InteractionPaymentOrder
