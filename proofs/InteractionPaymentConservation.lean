import InteractionPaymentDomain

open Aeneas Aeneas.Std mtg_engine

namespace InteractionPaymentConservation
open InteractionMana InteractionPaymentChoices InteractionPaymentDomain

 theorem sum_set_add (xs : List Nat) (i n : Nat) (hi : i < xs.length) :
    (xs.set i (xs[i]! + n)).sum = xs.sum + n := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp; omega
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      simpa [List.set, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        congrArg (x + ·) (ih i hi')

/-- Allocation moves mana from the remaining generic budget to the payment,
    preserving their sum; it cannot create or discard payment units. -/
theorem allocation_conserves (p : interaction.PartialPayment) (kind n : Nat)
    (hk : kind < 6) (hn : n ≤ p.remaining.val) :
    let s := allocation p.payment.amounts p.remaining kind n
    s.1.sum + s.2 = (amounts p.payment).sum + p.remaining.val := by
  dsimp [allocation]
  rw [sum_set_add _ kind n (by simpa [amounts] using hk)]
  change (amounts p.payment).sum + n + (p.remaining.val - n) = _
  omega

theorem expansions_conserve (pool : interaction.ManaPool) (kind total : Nat)
    (frontier : List interaction.PartialPayment) (hk : kind < 6)
    (hc : ∀ p ∈ frontier, (amounts p.payment).sum + p.remaining.val = total) :
    ∀ s ∈ expansions pool kind frontier, s.1.sum + s.2 = total := by
  intro s hs
  obtain ⟨p, hp, hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hs
  have hn' : n ≤ p.remaining.val := by
    have := List.mem_range.mp hn
    have := Nat.min_le_right ((amounts pool)[kind]! - (amounts p.payment)[kind]!) p.remaining.val
    unfold allocationLimit at *
    omega
  exact (allocation_conserves p kind n hk hn').trans (hc p hp)

@[step] theorem expand_conserves (pool : interaction.ManaPool)
    (frontier : alloc.vec.Vec interaction.PartialPayment) (kind : Usize) (total : Nat)
    (hk : kind.val < 6)
    (hp : ∀ p ∈ frontier.val, (amounts p.payment)[kind.val]! ≤ (amounts pool)[kind.val]!)
    (hc : ∀ p ∈ frontier.val, (amounts p.payment).sum + p.remaining.val = total)
    (hcap : frontier.length * 65536 < Usize.max) :
    interaction.expand_kind pool frontier kind ⦃ r =>
      ∀ p ∈ r.val, (amounts p.payment).sum + p.remaining.val = total ⦄ := by
  apply WP.spec_mono (expand_refines pool frontier kind hk hp hcap)
  intro r hr p hm
  have hs : signature p ∈ expansions pool kind.val frontier.val := by
    rw [← hr]
    exact List.mem_map_of_mem hm
  exact expansions_conserve pool kind.val total frontier.val hk hc _ hs

end InteractionPaymentConservation
