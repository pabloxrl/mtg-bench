import TriggerPlacement
open Aeneas Aeneas.Std mtg_engine
namespace TriggerOrder

/-- APNAP placement for this two-player engine: finish all active-player entries
before selecting the nonactive player. Empty batches return ordinary priority. -/
noncomputable def owner (batch : triggers.Batch) : Option Player := by
  classical
  exact if ∃ entry ∈ batch.pending.val, entry.source.controller = batch.active then
    some batch.active
  else if batch.pending.val = [] then none else some (TriggerPlacement.other batch.active)

/-- The actual extracted scan implements APNAP for every representable batch,
including active-player entries after any number of nonactive entries. This
component does not establish capture capacity or new-deck composition. -/
@[step] theorem actor (batch : triggers.Batch) :
    triggers.Batch.actor batch ⦃ result => result = owner batch ⦄ := by
  classical
  unfold triggers.Batch.actor triggers.Batch.actor_loop
  apply loop.spec_decr_nat (fun i => batch.pending.length - i.val)
    (fun i => i.val ≤ batch.pending.length ∧
      ∀ j (hj : j < batch.pending.val.length), j < i.val →
        batch.pending.val[j].source.controller ≠ batch.active)
  · intro i inv
    obtain ⟨bound, previous⟩ := inv
    unfold triggers.Batch.actor_loop.body
    by_cases hlt : i < alloc.vec.Vec.len batch.pending
    · have hidx : i.val < batch.pending.val.length := by scalar_tac
      have capacity := batch.pending.property
      simp only [hlt, ↓reduceIte]
      step as ⟨entry, lookup⟩
      have eqspec : Player.Insts.CoreCmpPartialEqPlayer.eq entry.source.controller batch.active =
          .ok (decide (entry.source.controller = batch.active)) := by
        cases entry.source.controller <;> cases batch.active <;>
          simp [Player.Insts.CoreCmpPartialEqPlayer.eq, Player.read_discriminant]
      rw [eqspec]
      simp only [bind_ok, decide_eq_true_eq]
      by_cases same_controller : entry.source.controller = batch.active
      · have member : entry ∈ batch.pending.val := by rw [lookup]; exact List.getElem_mem _
        simp [same_controller, owner, show ∃ e ∈ batch.pending.val, e.source.controller = batch.active from
          ⟨entry, member, same_controller⟩]
      · simp only [same_controller, ↓reduceIte]
        step as ⟨next, next_eq⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        intro j hj before
        by_cases earlier : j < i.val
        · exact previous j hj earlier
        · have at_index : j = i.val := by scalar_tac
          subst j
          simpa [lookup] using same_controller
    · have ended : i.val = batch.pending.val.length := by scalar_tac
      have absent : ¬∃ e ∈ batch.pending.val, e.source.controller = batch.active := by
        rintro ⟨e, member, same_controller⟩
        obtain ⟨j, hj, he⟩ := List.getElem_of_mem member
        exact previous j hj (by omega) (by simpa [he] using same_controller)
      cases active : batch.active <;>
        simp_all [alloc.vec.Vec.is_empty, Player.other, owner,
          TriggerPlacement.other, Player.Insts.CoreCmpPartialEqPlayer.eq, Player.read_discriminant]
      all_goals split_ifs <;> simp_all; aesop
  · simp

#print axioms actor
end TriggerOrder
