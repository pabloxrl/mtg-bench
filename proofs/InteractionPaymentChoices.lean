import InteractionMana

open Aeneas Aeneas.Std mtg_engine

namespace InteractionPaymentChoices
open InteractionMana

def signature (p : interaction.PartialPayment) : List Nat × Nat :=
  (amounts p.payment, p.remaining.val)

def allocation (a : Array U16 6#usize) (remaining : U16) (kind amount : Nat) : List Nat × Nat :=
  ((a.val.map UScalar.val).set kind ((a.val.map UScalar.val)[kind]! + amount), remaining.val - amount)

/-- The actual allocation loop enumerates every quantity from zero through its
    limit, with exact conservation of the remaining generic cost. -/
@[step] theorem allocation_loop (a : Array U16 6#usize) (remaining limit : U16)
    (kind : Usize) (result : alloc.vec.Vec interaction.PartialPayment)
    (hk : kind.val < 6) (hr : limit.val ≤ remaining.val)
    (hm : (a.val.map UScalar.val)[kind.val]! + limit.val ≤ 65535)
    (hcap : result.length + limit.val + 1 < Usize.max) :
    interaction.append_allocations_loop a remaining kind result limit 0#u16 ⦃ r =>
      r.val.map signature = result.val.map signature ++
        (List.range (limit.val + 1)).map (allocation a remaining kind.val) ⦄ := by
  unfold interaction.append_allocations_loop
  apply loop.spec_decr_nat
    (fun x => limit.val + 1 - x.2.val)
    (fun x => x.2.val ≤ limit.val ∧
      x.1.val.map signature = result.val.map signature ++
        (List.range x.2.val).map (allocation a remaining kind.val))
  · rintro ⟨cur, n⟩ ⟨hn, he⟩
    dsimp only at hn he
    have hlen : cur.length = result.length + n.val := by
      have := congrArg List.length he
      simpa using this
    unfold interaction.append_allocations_loop.body
    step as ⟨base, hb⟩
    have hbval : base.val = (a.val.map UScalar.val)[kind.val]! := by
      have hi : kind.val < a.val.length := by simpa using hk
      simp [hb, List.getElem?_eq_getElem hi]
    step as ⟨total, ht⟩
    step as ⟨updated, hu⟩
    step as ⟨left, hl⟩
    step as ⟨next, hnext⟩
    have hsig : signature {payment := {amounts := updated}, remaining := left} =
        allocation a remaining kind.val n.val := by
      simp [signature, allocation, amounts, hu, Array.set_val_eq, List.map_set, ht, hl, hbval]
    have hprefix : next.val.map signature = result.val.map signature ++
        (List.range (n.val + 1)).map (allocation a remaining kind.val) := by
      rw [hnext, List.map_append]
      simp only [List.map_cons, List.map_nil, hsig, he, List.range_succ, List.map_append,
        List.map_singleton, List.append_assoc]
    by_cases h : n = limit
    · simp only [h, ↓reduceIte, WP.spec_ok]
      simpa [h] using hprefix
    · simp only [h, ↓reduceIte]
      have hnlt : n.val < limit.val := by
        have hne : n.val ≠ limit.val := by intro heq; apply h; exact UScalar.eq_of_val_eq heq
        omega
      step
      constructor
      · scalar_tac
      constructor
      · simpa only [amount1_post] using hprefix
      · scalar_tac
  · simp

def allocationLimit (pool : interaction.ManaPool) (p : interaction.PartialPayment) (kind : Nat) : Nat :=
  min ((amounts pool)[kind]! - (amounts p.payment)[kind]!) p.remaining.val

@[step] theorem append_refines (pool : interaction.ManaPool) (p : interaction.PartialPayment)
    (kind : Usize) (result : alloc.vec.Vec interaction.PartialPayment)
    (hk : kind.val < 6)
    (hp : (amounts p.payment)[kind.val]! ≤ (amounts pool)[kind.val]!)
    (hcap : result.length + p.remaining.val + 1 < Usize.max) :
    interaction.append_allocations pool p kind result ⦃ r =>
      r.val.map signature = result.val.map signature ++
        (List.range (allocationLimit pool p kind.val + 1)).map
          (allocation p.payment.amounts p.remaining kind.val) ⦄ := by
  unfold interaction.append_allocations
  step as ⟨source, hs⟩
  step as ⟨paid, hpval⟩
  have hsval : source.val = (amounts pool)[kind.val]! := by
    have hi : kind.val < pool.amounts.val.length := by simpa using hk
    simp [amounts, hs, List.getElem?_eq_getElem hi]
  have hpaid : paid.val = (amounts p.payment)[kind.val]! := by
    have hi : kind.val < p.payment.amounts.val.length := by simpa using hk
    simp [amounts, hpval, List.getElem?_eq_getElem hi]
  step as ⟨available, ha⟩
  by_cases h : available < p.remaining
  · simp only [h, ↓reduceIte, bind_ok]
    apply WP.spec_mono (allocation_loop p.payment.amounts p.remaining available kind result hk
      (by scalar_tac) (by change (amounts p.payment)[kind.val]! + available.val ≤ 65535; scalar_tac)
      (by scalar_tac))
    intro r hr
    have he : allocationLimit pool p kind.val = available.val := by
      unfold allocationLimit
      rw [← hsval, ← hpaid, ← ha]
      apply Nat.min_eq_left
      scalar_tac
    simpa [he] using hr
  · simp only [h, ↓reduceIte, bind_ok]
    apply WP.spec_mono (allocation_loop p.payment.amounts p.remaining p.remaining kind result hk
      (by omega) (by change (amounts p.payment)[kind.val]! + p.remaining.val ≤ 65535; scalar_tac) hcap)
    intro r hr
    have he : allocationLimit pool p kind.val = p.remaining.val := by
      unfold allocationLimit
      rw [← hsval, ← hpaid, ← ha]
      apply Nat.min_eq_right
      scalar_tac
    simpa [he] using hr

def expansions (pool : interaction.ManaPool) (kind : Nat)
    (frontier : List interaction.PartialPayment) : List (List Nat × Nat) :=
  frontier.flatMap (fun p => (List.range (allocationLimit pool p kind + 1)).map
    (allocation p.payment.amounts p.remaining kind))

theorem expansions_bound (pool : interaction.ManaPool) (kind : Nat)
    (frontier : List interaction.PartialPayment) :
    (expansions pool kind frontier).length ≤ frontier.length * 65536 := by
  induction frontier with
  | nil => simp [expansions]
  | cons p ps ih =>
    have hlim : allocationLimit pool p kind ≤ 65535 := by
      have := Nat.min_le_right ((amounts pool)[kind]! - (amounts p.payment)[kind]!) p.remaining.val
      have hb : p.remaining.val ≤ 65535 := by scalar_tac
      exact this.trans hb
    simp only [expansions, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range, List.length_cons] at *
    omega

theorem expansions_step (pool : interaction.ManaPool) (kind : Nat)
    (frontier : List interaction.PartialPayment) (i : Nat) (hi : i < frontier.length) :
    expansions pool kind (frontier.take (i + 1)) = expansions pool kind (frontier.take i) ++
      (List.range (allocationLimit pool frontier[i] kind + 1)).map
        (allocation frontier[i].payment.amounts frontier[i].remaining kind) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [expansions, Option.toList_some, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

@[step] theorem expand_refines (pool : interaction.ManaPool)
    (frontier : alloc.vec.Vec interaction.PartialPayment) (kind : Usize)
    (hk : kind.val < 6)
    (hp : ∀ p ∈ frontier.val, (amounts p.payment)[kind.val]! ≤ (amounts pool)[kind.val]!)
    (hcap : frontier.length * 65536 < Usize.max) :
    interaction.expand_kind pool frontier kind ⦃ r =>
      r.val.map signature = expansions pool kind.val frontier.val ⦄ := by
  unfold interaction.expand_kind interaction.expand_kind_loop
  apply loop.spec_decr_nat
    (fun x => frontier.length - x.2.val)
    (fun x => x.2.val ≤ frontier.length ∧
      x.1.val.map signature = expansions pool kind.val (frontier.val.take x.2.val))
  · rintro ⟨cur, i⟩ ⟨hi, he⟩
    dsimp only at hi he
    have hb : cur.length ≤ i.val * 65536 := by
      have h := expansions_bound pool kind.val (frontier.val.take i.val)
      have hl := List.length_take_le i.val frontier.val
      have heq := congrArg List.length he
      simp only [List.length_map] at heq
      change cur.val.length ≤ i.val * 65536
      omega
    unfold interaction.expand_kind_loop.body
    by_cases hlt : i < alloc.vec.Vec.len frontier
    · have hidx : i.val < frontier.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨p, hpval⟩
      have hpaid := hp p (by rw [hpval]; exact List.getElem_mem _)
      have hremaining : p.remaining.val ≤ 65535 := by scalar_tac
      step with append_refines pool p kind cur hk hpaid (by scalar_tac) as ⟨next, hn⟩
      step
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [i2_post, expansions_step pool kind.val _ _ hidx, ← hpval]
      simpa only [he] using hn
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hend : i.val = frontier.length := by scalar_tac
      simpa [hend] using he
  · simp [expansions]

def complete (frontier : List interaction.PartialPayment) : List interaction.ManaPool :=
  frontier.flatMap (fun p => if p.remaining = 0#u16 then [p.payment] else [])

theorem complete_bound (frontier : List interaction.PartialPayment) :
    (complete frontier).length ≤ frontier.length := by
  induction frontier with
  | nil => simp [complete]
  | cons p ps ih =>
    simp only [complete, List.flatMap_cons, List.length_append, List.length_cons] at *
    split_ifs <;> simp_all <;> omega

theorem complete_step (frontier : List interaction.PartialPayment) (i : Nat)
    (hi : i < frontier.length) :
    complete (frontier.take (i + 1)) = complete (frontier.take i) ++
      (if frontier[i].remaining = 0#u16 then [frontier[i].payment] else []) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [complete, Option.toList_some, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

@[step] theorem complete_refines (frontier : alloc.vec.Vec interaction.PartialPayment)
    (hcap : frontier.length < Usize.max) :
    interaction.payments_loop0_loop1 frontier (alloc.vec.Vec.new interaction.ManaPool) 0#usize ⦃ r =>
      r.val = complete frontier.val ⦄ := by
  unfold interaction.payments_loop0_loop1
  apply loop.spec_decr_nat
    (fun x => frontier.length - x.2.val)
    (fun x => x.2.val ≤ frontier.length ∧ x.1.val = complete (frontier.val.take x.2.val))
  · rintro ⟨cur, i⟩ ⟨hi, he⟩
    dsimp only at hi he
    have hb : cur.length ≤ i.val := by
      change cur.val.length ≤ i.val
      rw [he]
      exact (complete_bound _).trans (List.length_take_le _ _)
    unfold interaction.payments_loop0_loop1.body
    by_cases hlt : i < alloc.vec.Vec.len frontier
    · have hidx : i.val < frontier.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨p, hp⟩
      by_cases h : p.remaining = 0#u16
      · simp only [h, ↓reduceIte]
        step as ⟨next, hn⟩
        step
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [i2_post, complete_step _ _ hidx, ← hp]
        simpa [h, he] using hn
      · simp only [h, ↓reduceIte, bind_ok]
        step
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [i2_post, complete_step _ _ hidx, ← hp]
        simp [h, he]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hend : i.val = frontier.length := by scalar_tac
      simpa [hend] using he
  · simp [complete]

end InteractionPaymentChoices
