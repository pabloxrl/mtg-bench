namespace TokenIdentity

def ids (start amount : Nat) := (List.range amount).map (fun i => start + i)

theorem fresh (old : List Nat) (start amount : Nat)
    (unique : old.Nodup) (bound : ∀ x ∈ old, x < start) :
    (old ++ ids start amount).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨unique, ?_, ?_⟩
  · unfold ids
    rw [← List.range'_eq_map_range]
    exact List.nodup_range' 1
  · intro x hx y hy
    unfold ids at hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
    have := bound x hx
    omega

theorem bounded (old : List Nat) (start amount : Nat)
    (bound : ∀ x ∈ old, x < start) (capacity : start + amount ≤ 240) :
    ∀ x ∈ old ++ ids start amount, x < start + amount ∧ x < 240 := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · have := bound x h
    omega
  · unfold ids at h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp hi
    omega

theorem witness :
    [78, 79].Nodup ∧ (∀ x ∈ [78, 79], x < (80 : Nat)) ∧
    80 + 2 ≤ 240 ∧ [78, 79] ++ ids 80 2 = [78, 79, 80, 81] := by
  decide

end TokenIdentity
