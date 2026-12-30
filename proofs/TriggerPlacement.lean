import generated.MtgEngine

open Aeneas Aeneas.Std mtg_engine

namespace TriggerPlacement

def same : Player → Player → Bool
  | .One, .One | .Two, .Two => true
  | _, _ => false

def other : Player → Player
  | .One => .Two
  | .Two => .One

private theorem player_eq (a b : Player) :
    Player.Insts.CoreCmpPartialEqPlayer.eq a b = .ok (same a b) := by
  cases a <;> cases b <;>
    simp [Player.Insts.CoreCmpPartialEqPlayer.eq, Player.read_discriminant, same]

@[local simp] private theorem other_refines (p : Player) :
    Player.other p = .ok (other p) := by
  cases p <;> simp [Player.other, Player.Insts.CoreCmpPartialEqPlayer.eq,
    Player.read_discriminant, other]


/-- Empty captured batches leave ordinary priority handling in control. This
component statement is not a whole-game composition claim. -/
@[step] theorem empty_actor (batch : triggers.Batch) (empty : batch.pending.val = []) :
    triggers.Batch.actor batch ⦃ result => result = none ⦄ := by
  unfold triggers.Batch.actor triggers.Batch.actor_loop
  apply loop.spec_decr_nat (fun _ => 0) (fun i => i = 0#usize)
  · intro i hi
    subst i
    unfold triggers.Batch.actor_loop.body
    simp [alloc.vec.Vec.len, alloc.vec.Vec.is_empty, empty]
  · rfl

@[simp] theorem empty_actor_eq (batch : triggers.Batch) (empty : batch.pending.val = []) :
    triggers.Batch.actor batch = .ok none := by
  have h := empty_actor batch empty
  cases result : triggers.Batch.actor batch using Result.cases <;> simp_all

/-- Once every active-player entry has been placed, only the other
controller can place the remaining batch. No source lookup is involved. -/
@[step] theorem other_actor (batch : triggers.Batch)
    (bound : batch.pending.length < Usize.max)
    (nonempty : batch.pending.val ≠ [])
    (controllers : ∀ entry ∈ batch.pending.val,
      same entry.source.controller batch.active = false) :
    triggers.Batch.actor batch ⦃ result =>
      result = some (other batch.active) ⦄ := by
  unfold triggers.Batch.actor triggers.Batch.actor_loop
  apply loop.spec_decr_nat (fun i => batch.pending.length - i.val)
    (fun i => i.val ≤ batch.pending.length)
  · intro i hi
    unfold triggers.Batch.actor_loop.body
    by_cases hlt : i < alloc.vec.Vec.len batch.pending
    · have hidx : i.val < batch.pending.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨entry, he⟩
      have member : entry ∈ batch.pending.val := by
        rw [he]
        exact List.getElem_mem _
      simp only [player_eq, controllers entry member,
        bind_ok, Bool.false_eq_true, ↓reduceIte]
      step
      scalar_tac
    · simp [hlt, alloc.vec.Vec.is_empty, nonempty]
  · simp

/-- An active-player entry at the front takes precedence over every other
entry. This checks the early-return branch of the extracted scan. -/
@[step] theorem active_head (batch : triggers.Batch) (entry : triggers.Captured)
    (rest : List triggers.Captured) (pending : batch.pending.val = entry :: rest)
    (controller : entry.source.controller = batch.active) :
    triggers.Batch.actor batch ⦃ result => result = some batch.active ⦄ := by
  unfold triggers.Batch.actor triggers.Batch.actor_loop
  apply loop.spec_decr_nat (fun _ => 0) (fun i => i = 0#usize)
  · intro i hi
    subst i
    unfold triggers.Batch.actor_loop.body
    have hlt : 0#usize < alloc.vec.Vec.len batch.pending := by
      simp [alloc.vec.Vec.len, pending]
    simp only [hlt, ↓reduceIte]
    step as ⟨selected, hs⟩
    have he : selected = entry := by simpa [pending] using hs
    subst selected
    cases active : batch.active <;>
      simp [player_eq, he, controller, active, same]
  · rfl

/-- Placement ownership scanning terminates for every representable batch.
This does not bound batch creation or prove capacity for future captures. -/
@[step] theorem actor_total (batch : triggers.Batch) :
    triggers.Batch.actor batch ⦃ _ => True ⦄ := by
  unfold triggers.Batch.actor triggers.Batch.actor_loop
  apply loop.spec_decr_nat (fun i => batch.pending.length - i.val)
    (fun i => i.val ≤ batch.pending.length)
  · intro i bound
    unfold triggers.Batch.actor_loop.body
    by_cases hlt : i < alloc.vec.Vec.len batch.pending
    · have hidx : i.val < batch.pending.val.length := by scalar_tac
      have capacity := batch.pending.property
      simp only [hlt, ↓reduceIte]
      step as ⟨entry,lookup⟩
      rw [player_eq]
      simp only [bind_ok]
      split_ifs
      · simp
      · step
        scalar_tac
    · simp only [hlt, ↓reduceIte, alloc.vec.Vec.is_empty, bind_ok]
      split_ifs <;> simp
  · simp

/-- Returning ordinary priority is possible only when the captured batch is empty. -/
@[step] theorem actor_presence (batch : triggers.Batch) :
    triggers.Batch.actor batch ⦃ actor => actor = none ↔ batch.pending.val = [] ⦄ := by
  unfold triggers.Batch.actor triggers.Batch.actor_loop
  apply loop.spec_decr_nat (fun i => batch.pending.length - i.val)
    (fun i => i.val ≤ batch.pending.length)
  · intro i bound
    unfold triggers.Batch.actor_loop.body
    by_cases hlt : i < alloc.vec.Vec.len batch.pending
    · have hidx : i.val < batch.pending.val.length := by scalar_tac
      have capacity := batch.pending.property
      have nonempty : batch.pending.val ≠ [] := by
        intro empty
        simp [empty] at hidx
      simp only [hlt, ↓reduceIte]
      step as ⟨entry,lookup⟩
      rw [player_eq]
      simp only [bind_ok]
      split_ifs
      · simp [nonempty]
      · step
        scalar_tac
    · simp only [hlt, ↓reduceIte, alloc.vec.Vec.is_empty, bind_ok]
      split_ifs <;> simp_all
  · simp

 theorem none_is_empty (batch : triggers.Batch)
    (actor : triggers.Batch.actor batch = .ok none) : batch.pending.val = [] := by
  have checked := actor_presence batch
  rw [actor, WP.spec_ok] at checked
  exact checked.mp rfl

end TriggerPlacement
