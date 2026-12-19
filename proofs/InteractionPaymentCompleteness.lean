import InteractionPaymentSoundness

open Aeneas Aeneas.Std mtg_engine

namespace InteractionPaymentCompleteness
open InteractionMana InteractionPaymentChoices InteractionPaymentDomain

/-- The completion filter neither drops nor invents a fully allocated candidate. -/
theorem complete_membership (frontier : List interaction.PartialPayment)
    (payment : interaction.ManaPool) :
    payment ∈ complete frontier ↔
      ∃ p ∈ frontier, p.remaining = 0#u16 ∧ p.payment = payment := by
  simp only [complete, List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, hm⟩
    by_cases h : p.remaining = 0#u16
    · simp only [h, ↓reduceIte, List.mem_singleton] at hm
      exact ⟨p, hp, h, hm.symm⟩
    · simp [h] at hm
  · rintro ⟨p, hp, hz, he⟩
    exact ⟨p, hp, by simp [hz, he]⟩

/-- Every affordable allocation of a selected kind is represented, including
    both zero allocation and spending the entire remaining budget. -/
theorem expansion_membership (pool : interaction.ManaPool)
    (frontier : List interaction.PartialPayment) (kind : Nat)
    (p : interaction.PartialPayment) (n : Nat)
    (hp : p ∈ frontier) (hn : n ≤ allocationLimit pool p kind) :
    allocation p.payment.amounts p.remaining kind n ∈ expansions pool kind frontier := by
  apply List.mem_flatMap.mpr
  refine ⟨p, hp, ?_⟩
  apply List.mem_map.mpr
  exact ⟨n, List.mem_range.mpr (by omega), rfl⟩

@[step] theorem expand_covers (pool : interaction.ManaPool)
    (frontier : alloc.vec.Vec interaction.PartialPayment) (kind : Usize)
    (hk : kind.val < 6)
    (ha : ∀ p ∈ frontier.val, (amounts p.payment)[kind.val]! ≤ (amounts pool)[kind.val]!)
    (hcap : frontier.length * 65536 < Usize.max) :
    interaction.expand_kind pool frontier kind ⦃ r =>
      ∀ p ∈ frontier.val, ∀ n, n ≤ allocationLimit pool p kind.val →
        ∃ next ∈ r.val, signature next = allocation p.payment.amounts p.remaining kind.val n ⦄ := by
  apply WP.spec_mono (expand_refines pool frontier kind hk ha hcap)
  intro r hr p hp n hn
  have hm := expansion_membership pool frontier.val kind.val p n hp hn
  rw [← hr] at hm
  exact List.mem_map.mp hm

/-- Within one partial payment, different legal quantities cannot become the
    same allocation. This alone does not establish global menu uniqueness. -/
theorem allocation_injective (p : interaction.PartialPayment) (kind n m : Nat)
    (hn : n ≤ p.remaining.val) (hm : m ≤ p.remaining.val)
    (he : allocation p.payment.amounts p.remaining kind n =
      allocation p.payment.amounts p.remaining kind m) : n = m := by
  have hremaining := congrArg Prod.snd he
  simp only [allocation] at hremaining
  omega

end InteractionPaymentCompleteness
