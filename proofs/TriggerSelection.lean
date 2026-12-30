import TriggerPlacement

open Aeneas Aeneas.Std mtg_engine
namespace TriggerSelection

/-- With placement complete, an attempted selection leaves the captured batch unchanged. -/
theorem empty (batch : triggers.Batch) (player : Player) (index : Usize)
    (pending : batch.pending.val = []) :
    triggers.Batch.take batch player index = .ok (none, batch) := by
  simp [triggers.Batch.take, TriggerPlacement.empty_actor_eq batch pending]

/-- Ownership is checked before indexing, including an out-of-range index. -/
theorem wrong_controller (batch : triggers.Batch) (player actor : Player) (index : Usize)
    (owner : triggers.Batch.actor batch = .ok (some actor)) (different : actor ≠ player) :
    triggers.Batch.take batch player index = .ok (none, batch) := by
  cases actor <;> cases player <;>
    simp_all [triggers.Batch.take, Player.Insts.CoreCmpPartialEqPlayer.eq,
      Player.read_discriminant]

/-- Invalid indices cannot consume an entry, even for the correct controller. -/
theorem out_of_range (batch : triggers.Batch) (player : Player) (index : Usize)
    (owner : triggers.Batch.actor batch = .ok (some player))
    (bound : batch.pending.length ≤ index.val) :
    triggers.Batch.take batch player index = .ok (none, batch) := by
  have outside : index ≥ alloc.vec.Vec.len batch.pending := by scalar_tac
  cases player <;>
    simp [triggers.Batch.take, owner, Player.Insts.CoreCmpPartialEqPlayer.eq,
      Player.read_discriminant, outside]

/-- The active controller cannot consume the other controller's entry while
ordering its own simultaneous triggers. -/
@[step] theorem wrong_entry (batch : triggers.Batch) (player : Player) (index : Usize)
    (owner : triggers.Batch.actor batch = .ok (some player))
    (bound : index.val < batch.pending.val.length)
    (different : batch.pending.val[index.val].source.controller ≠ player) :
    triggers.Batch.take batch player index ⦃ r => r = (none, batch) ⦄ := by
  have inside : ¬index ≥ alloc.vec.Vec.len batch.pending := by scalar_tac
  unfold triggers.Batch.take
  rw [owner]
  cases hp : player <;>
    simp [Player.Insts.CoreCmpPartialEqPlayer.eq, Player.read_discriminant, inside]
  all_goals
    step as ⟨entry, selected⟩
    rw [selected]
    cases hc : batch.pending.val[index.val].source.controller <;>
      simp_all [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        Player.Insts.CoreCmpPartialEqPlayer.eq, Player.read_discriminant]

#print axioms wrong_entry

#print axioms empty
#print axioms wrong_controller
#print axioms out_of_range
end TriggerSelection
