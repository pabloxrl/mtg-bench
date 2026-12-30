import SharedTriggerOrdered

open Aeneas Aeneas.Std mtg_engine
namespace SharedOwnerWitness
noncomputable section

/-- APNAP ownership always names a controller represented in the captured
batch, including when every source has already disappeared. -/
theorem exists_entry (batch : triggers.Batch) (player : Player)
    (owner : TriggerOrder.owner batch = some player) :
    ∃ captured ∈ batch.pending.val, captured.source.controller = player := by
  unfold TriggerOrder.owner at owner
  split at owner
  · rename_i present
    have equal : batch.active = player := Option.some.inj owner
    simpa only [equal] using present
  · rename_i absent
    split at owner
    · contradiction
    · rename_i nonempty
      have equal : TriggerPlacement.other batch.active = player := Option.some.inj owner
      obtain ⟨captured,member⟩ := List.exists_mem_of_ne_nil batch.pending.val nonempty
      refine ⟨captured,member,?_⟩
      have different : captured.source.controller ≠ batch.active := by
        intro same
        exact absent ⟨captured,member,same⟩
      rw [← equal]
      cases active : batch.active <;> cases controller : captured.source.controller <;>
        simp [active,controller,TriggerPlacement.other] at different ⊢

#print axioms exists_entry
end
end SharedOwnerWitness
