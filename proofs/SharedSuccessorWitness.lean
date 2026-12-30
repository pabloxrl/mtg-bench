import SharedAssignmentSelection
import SharedTriggerOrdered

open Aeneas Aeneas.Std mtg_engine
namespace SharedSuccessorWitness

theorem pendingDamageChoice (g : Game) (actions : List Action) (i : Usize) (pending : AdvancedPending.Next g (some i)) (menu : SharedDamageMenu.Menu g actions) : ∃ a ∈ actions, a ≠ Action.Concede := by
  rcases menu with ⟨hn,rfl⟩ | ⟨j,c,hj,hc,rfl⟩
  · have bad := SharedAssignmentSelection.next_unique pending hn
    contradiction
  · obtain ⟨_,d,hd,hp,_⟩ := hj
    have he := Option.some.inj (hd.symm.trans hc)
    subst d
    have nonempty : c.blockers.val ≠ [] := by
      intro empty
      simp [AdvancedPending.pending, empty] at hp
    obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil c.blockers.val nonempty
    have hm := (SharedAssignmentSelection.assign_mem g c c.attacker b).mpr ⟨rfl,hb⟩
    exact ⟨.Assign c.attacker b, by simp [hm], by simp⟩

theorem ownedTriggerChoice (g : Game) (player : Player) (candidates : List Target) (n : Nat) (captured : triggers.Captured) (selected : g.triggers.pending.val[n]? = some captured) (owner : captured.source.controller = player) : ∃ a ∈ SharedTriggerOrdered.entry g player candidates n, a ≠ Action.Concede := by
  unfold SharedTriggerOrdered.entry
  simp only [selected, owner, ↓reduceIte]
  generalize ActivatedTargets.selectedList captured.program.targets candidates = targets
  have safe : ∀ a ∈ SharedTriggerSelections.choices g (OpeningActions.index n) captured.program targets,
      a ≠ Action.Concede := by
    intro a ha
    unfold SharedTriggerSelections.choices at ha
    simp at ha
    grind
  cases h : SharedTriggerSelections.choices g (OpeningActions.index n) captured.program targets with
  | nil =>
    exact ⟨.RemoveUnplaceableTrigger (OpeningActions.index n), by simp, by simp⟩
  | cons a rest =>
    exact ⟨a, by simp, safe a (by rw [h]; simp)⟩

#print axioms pendingDamageChoice
#print axioms ownedTriggerChoice
end SharedSuccessorWitness
