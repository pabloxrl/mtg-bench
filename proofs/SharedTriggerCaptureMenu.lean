import SharedTriggerSelections
import SharedTriggerShape

open Aeneas Aeneas.Std mtg_engine
namespace SharedTriggerCaptureMenu
noncomputable section

/-- Menu membership carries the captured index and controller, independently
of whether the original battlefield source still exists. -/
def Owned (g : Game) (player : Player) : Action → Prop
  | .PlaceTrigger index _ | .RemoveUnplaceableTrigger index =>
    ∃ inside : index.val < g.triggers.pending.length,
      g.triggers.pending.val[index.val].source.controller = player
  | _ => False

@[step] theorem refines (g : Game) (player : Player) (candidates : alloc.vec.Vec Target)
    (ready : SharedTargets.Ready g) (registry : SharedTriggerRegistry.Pending g)
    (targets : candidates.length ≤ 482) (pending : g.triggers.pending.length ≤ 80) :
    TriggerMenu.captureLoop g player candidates (alloc.vec.Vec.new Action) 0#usize ⦃ r =>
      r.length ≤ g.triggers.pending.length * 483 ∧ ∀ a ∈ r.val, Owned g player a ⦄ := by
  unfold TriggerMenu.captureLoop triggers.Game.trigger_actions_loop0
  apply loop.spec_decr_nat
    (fun x => g.triggers.pending.length - x.2.val)
    (fun x => x.2.val ≤ g.triggers.pending.length ∧ x.1.length ≤ x.2.val * 483 ∧
      ∀ a ∈ x.1.val, Owned g player a)
  · rintro ⟨cur,index⟩ ⟨position,count,owned⟩
    dsimp only at position count owned
    have big : 100000 < Usize.max := by scalar_tac
    unfold triggers.Game.trigger_actions_loop0.body triggers.Batch.impl.pending
    simp only [bind_ok]
    by_cases next : index.val < g.triggers.pending.length
    · have htest : index < Slice.len (alloc.vec.Vec.deref g.triggers.pending)  := by simpa [Slice.len,alloc.vec.Vec.deref,alloc.vec.Vec.length] using next
      simp only [htest,↓reduceIte]
      step as ⟨entry,lookup⟩
      simp only [alloc.vec.Vec.deref,Slice.from_val] at lookup
      have member : entry ∈ g.triggers.pending.val := by rw [lookup]; exact List.getElem_mem _
      have comparison : Player.Insts.CoreCmpPartialEqPlayer.eq entry.source.controller player =
          .ok (decide (entry.source.controller = player)) := by
        cases entry.source.controller <;> cases player <;>
          simp [Player.Insts.CoreCmpPartialEqPlayer.eq,Player.read_discriminant]
      rw [comparison]
      simp only [bind_ok,decide_eq_true_eq]
      by_cases controller : entry.source.controller = player
      · simp only [controller,↓reduceIte,bind_ok]
        step with ActivatedTargets.selected (alloc.vec.Vec.deref candidates) entry.program.targets
          (SharedTriggerShape.captured entry (registry entry member)) (by simpa [alloc.vec.Vec.deref] using (show candidates.length < Usize.max by omega)) as ⟨selections,selected⟩
        have bound : selections.length ≤ 482 := by
          rw [alloc.vec.Vec.length,selected]
          exact SharedTriggerShape.count _ _ (by simpa [alloc.vec.Vec.deref] using targets)
        have selection := SharedTriggerSelections.refines g index entry.program selections cur ready
          (by scalar_tac)
        unfold TriggerMenu.selectionLoop at selection
        step with selection as ⟨output,found,choices,seen⟩
        have outputBound : output.length ≤ cur.length + 482 := by
          have b := SharedTriggerSelections.bound g index entry.program selections.val
          have len := congrArg List.length choices
          simp only [List.length_append] at len
          change output.val.length ≤ cur.val.length + 482
          change selections.val.length ≤ 482 at bound
          omega
        have all : ∀ a ∈ output.val, Owned g player a := by
          intro a ha
          rw [choices] at ha
          rcases List.mem_append.mp ha with old | added
          · exact owned a old
          · obtain ⟨target,_,rfl⟩ := List.mem_map.mp added
            exact ⟨next,by rw [← lookup]; exact controller⟩
        split_ifs with hasChoice
        · step as ⟨inc,increment⟩
          refine ⟨by scalar_tac,by scalar_tac,all,by scalar_tac⟩
        · step as ⟨pushed,push⟩
          step as ⟨inc,increment⟩
          refine ⟨by scalar_tac,?_,?_,by scalar_tac⟩
          · have len := congrArg List.length push
            simp only [List.length_append,List.length_singleton] at len
            scalar_tac
          · intro a ha
            rw [push] at ha
            rcases List.mem_append.mp ha with prior | added
            · exact all a prior
            · rw [List.mem_singleton.mp added]
              exact ⟨next,by rw [← lookup]; exact controller⟩
      · simp only [controller,↓reduceIte]
        step as ⟨inc,increment⟩
        exact ⟨by scalar_tac,by scalar_tac,owned,by scalar_tac⟩
    · have htest : ¬index < Slice.len (alloc.vec.Vec.deref g.triggers.pending)  := by simpa [Slice.len,alloc.vec.Vec.deref,alloc.vec.Vec.length] using next
      simp only [htest,↓reduceIte,WP.spec_ok]
      exact ⟨by scalar_tac,owned⟩
  · simp [alloc.vec.Vec.new]

#print axioms refines
end
end SharedTriggerCaptureMenu
