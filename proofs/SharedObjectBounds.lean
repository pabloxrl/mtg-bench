import SharedReservation

open Aeneas Aeneas.Std mtg_engine
namespace SharedObjectBounds

/-- The allocated-ID interval bounds all battlefield objects, including tokens.
No physical-card-count assumption occurs in this argument. -/
theorem total (g : Game) (fresh : InteractionIdentity.Fresh g) (budget : TokenCapacity.Budget g) :
    g.seats.val[0].board.length + g.seats.val[1].board.length ≤ 240 := by
  have sub : InteractionIdentity.ids g ⊆ List.range g.next_id.val := by
    intro id member
    exact List.mem_range.mpr (fresh.below id member)
  have bound := fresh.unique.length_le_of_subset sub
  have cap : g.next_id.val ≤ 240 := by unfold TokenCapacity.Budget at budget; omega
  simp only [InteractionIdentity.ids,List.length_append,List.length_map,List.length_range] at bound
  change g.seats.val[0].board.val.length + g.seats.val[1].board.val.length ≤ g.next_id.val at bound
  simp only [alloc.vec.Vec.length]
  omega

theorem boards (g : Game) (fresh : InteractionIdentity.Fresh g) (budget : TokenCapacity.Budget g) :
    ∀ i : Fin 2, g.seats.val[i.val].board.length ≤ 240 := by
  have bound := total g fresh budget
  intro i
  fin_cases i <;> simp only [Fin.val_zero,Fin.val_one] <;> omega

theorem counter_used (g : Game) (i : Fin 2) (p : Permanent) (member : p ∈ g.seats.val[i.val].board.val) :
    p.plus_one_counters.val ≤ CounterCapacity.used g := by
  have one : p.plus_one_counters.val ≤ (g.seats.val[i.val].board.val.map (fun p => p.plus_one_counters.val)).sum := by
    apply List.single_le_sum (fun n _ => Nat.zero_le n)
    exact List.mem_map.mpr ⟨p,member,rfl⟩
  unfold CounterCapacity.used
  fin_cases i <;> simp at one <;> omega

theorem counter_bound (g : Game) (budget : CounterCapacity.Budget g) :
    ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.plus_one_counters.val ≤ 320 := by
  intro i p member
  have one := counter_used g i p member
  unfold CounterCapacity.Budget at budget
  omega

/-- Reserved additions discharge actual U16 counter arithmetic before execution. -/
theorem counter_safe (g : Game) (amount : U16)
    (reserved : CounterCapacity.used g + CounterCapacity.remaining g + amount.val ≤ 320) :
    ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, CounterScan.Safe amount p := by
  intro i p member
  have one := counter_used g i p member
  have big : 320 ≤ U16.max := by simp [U16.max,U16.numBits]
  unfold CounterScan.Safe
  omega

#print axioms total
#print axioms counter_safe
end SharedObjectBounds
