import InteractionPaymentReachability

open Aeneas Aeneas.Std mtg_engine

namespace InteractionPaymentPrefix
open InteractionMana InteractionPaymentChoices InteractionPaymentReachability InteractionPaymentDomain InteractionPaymentCompleteness

def Prefix (cost : registry.ManaCost) (desired : interaction.ManaPool)
    (kind : Nat) (p : interaction.PartialPayment) : Prop :=
  (∀ j, j < 6 → (amounts p.payment)[j]! =
    if j < kind then (amounts desired)[j]! else required cost j) ∧
  p.remaining.val + genericPaid cost desired kind = cost.generic.val

theorem allocation_advances (pool desired : interaction.ManaPool)
    (cost : registry.ManaCost) (p next : interaction.PartialPayment) (kind : Nat)
    (hk : kind < 6) (hd : Payable cost pool desired) (hp : Prefix cost desired kind p)
    (he : signature next = allocation p.payment.amounts p.remaining kind
      ((amounts desired)[kind]! - required cost kind)) :
    Prefix cost desired (kind + 1) next := by
  have hcur : (amounts p.payment)[kind]! = required cost kind := by
    simpa using hp.1 kind hk
  have ha := congrArg Prod.fst he
  have hr := congrArg Prod.snd he
  change amounts next.payment = (amounts p.payment).set kind
    ((amounts p.payment)[kind]! + ((amounts desired)[kind]! - required cost kind)) at ha
  change next.remaining.val = p.remaining.val - ((amounts desired)[kind]! - required cost kind) at hr
  have hn := next_allocation_affordable pool desired cost p kind hk hd hcur hp.2
  have hnrem : (amounts desired)[kind]! - required cost kind ≤ p.remaining.val :=
    hn.trans (Nat.min_le_right _ _)
  refine ⟨?_, ?_⟩
  · intro j hj
    rw [ha]
    rw [getElem!_pos _ j (by simpa [amounts] using hj)]
    simp only [List.getElem_set]
    by_cases heq : kind = j
    · subst j
      simp only [↓reduceIte]
      have hmin := (hd.2 kind hk).1
      rw [hcur]
      simp only [Nat.lt_succ_self, ↓reduceIte]
      omega
    · have hiff : j < kind + 1 ↔ j < kind := by omega
      simp only [heq, ↓reduceIte, hiff]
      have hjlen : j < (amounts p.payment).length := by simpa [amounts] using hj
      simpa only [getElem!_pos (amounts p.payment) j hjlen] using hp.1 j hj
  · rw [hr, genericPaid_succ]
    have hb := hp.2
    omega

@[step] theorem six_kinds_reaches (pool desired : interaction.ManaPool) (cost : registry.ManaCost)
    (frontier : alloc.vec.Vec interaction.PartialPayment)
    (hp : ∀ p ∈ frontier.val, Valid pool p) (hlen : frontier.length ≤ 1)
    (hd : Payable cost pool desired)
    (hstart : ∃ p ∈ frontier.val, Prefix cost desired 0 p) :
    interaction.payments_loop0_loop0 pool frontier 0#usize ⦃ r =>
      (∀ p ∈ r.val, Valid pool p) ∧ r.length ≤ 117649 ∧ ∃ p ∈ r.val, Prefix cost desired 6 p ⦄ := by
  unfold interaction.payments_loop0_loop0
  apply loop.spec_decr_nat
    (fun x => 6 - x.2.val)
    (fun x => x.2.val ≤ 6 ∧ (∀ p ∈ x.1.val, Valid pool p) ∧ x.1.length ≤ 7 ^ x.2.val ∧ ∃ p ∈ x.1.val, Prefix cost desired x.2.val p)
  · rintro ⟨cur, kind⟩ ⟨hk, hv, hl, hreach⟩
    dsimp only at hk hv hl hreach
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
      · obtain ⟨p, hp, hprefix⟩ := hreach
        have hcur : (amounts p.payment)[kind.val]! = required cost kind.val := by
          simpa using hprefix.1 kind.val hkind
        have hallowed := next_allocation_affordable pool desired cost p kind.val hkind hd hcur hprefix.2
        have hm := expansion_membership pool cur.val kind.val p _ hp hallowed
        rw [← hsig] at hm
        obtain ⟨q, hq, heq⟩ := List.mem_map.mp hm
        refine ⟨q, hq, ?_⟩
        rw [kind1_post]
        exact allocation_advances pool desired cost p q kind.val hkind hd hprefix heq
    · simp only [h, ↓reduceIte, WP.spec_ok]
      have he : kind.val = 6 := by scalar_tac
      exact ⟨hv, (by simpa [he] using hl), (by simpa [he] using hreach)⟩
  · simpa using And.intro hp (And.intro hlen hstart)

end InteractionPaymentPrefix
