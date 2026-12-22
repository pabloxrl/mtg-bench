import InteractionTargetMenu

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedTargets

/-- The selected single-target activation forms enumerate the actual target
    pool in order; legality is checked separately by the shared program filter. -/
@[step] theorem singles (targets : Slice Target) (initial : alloc.vec.Vec Targets)
    (capacity : initial.length + targets.length < Usize.max) :
    activated.target_selections_loop0 targets initial 0#usize ⦃ r =>
      r.val = initial.val ++ targets.val.map Targets.One ⦄ := by
  unfold activated.target_selections_loop0
  apply loop.spec_decr_nat
    (fun x => targets.length - x.2.val)
    (fun x => x.2.val ≤ targets.length ∧
      x.1.val = initial.val ++ (targets.val.take x.2.val).map Targets.One)
  · rintro ⟨cur, i⟩ ⟨hi, he⟩
    dsimp only at hi he
    have bound : cur.length ≤ initial.length + i.val := by
      change cur.val.length ≤ initial.val.length + i.val
      rw [he, List.length_append, List.length_map]
      have := List.length_take_le i.val targets.val
      omega
    unfold activated.target_selections_loop0.body
    by_cases hlt : i < Slice.len targets
    · have hidx : i.val < targets.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨target, ht⟩
      step as ⟨next, hn⟩
      step as ⟨inc, hinc⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have takeNext : (targets.val.take (i.val + 1)).map Targets.One =
          (targets.val.take i.val).map Targets.One ++ [Targets.One targets.val[i.val]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hidx]
        simp only [List.map_append, Option.toList_some, List.map_cons, List.map_nil]
      rw [hinc]
      simpa only [takeNext, he, ht, List.append_assoc] using hn
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hend : i.val = targets.length := by scalar_tac
      simpa [hend] using he
  · simp

@[step] theorem untargeted (targets : Slice Target) :
    activated.target_selections .None targets ⦃ r => r.val = [.None] ⦄ := by
  unfold activated.target_selections
  step
  simp_all [alloc.vec.Vec.new]

@[step] theorem targeted (targets : Slice Target) (filter : spells.TargetFilter)
    (capacity : targets.length < Usize.max) :
    activated.target_selections (.One filter) targets ⦃ r =>
      r.val = targets.val.map Targets.One ⦄ := by
  unfold activated.target_selections
  apply WP.spec_mono (singles targets (alloc.vec.Vec.new Targets) (by simpa [alloc.vec.Vec.new] using capacity))
  intro r hr
  simpa [alloc.vec.Vec.new] using hr

def selectedList (choices : spells.TargetChoices) (targets : List Target) : List Targets :=
  match choices with
  | .None => [.None]
  | .One _ => targets.map Targets.One
  | .TwoDistinct _ _ => []

/-- Two-target forms are excluded by this theorem's explicit shape condition. -/
@[step] theorem selected (targets : Slice Target) (choices : spells.TargetChoices)
    (shape : choices = .None ∨ ∃ filter, choices = .One filter)
    (capacity : targets.length < Usize.max) :
    activated.target_selections choices targets ⦃ r => r.val = selectedList choices targets.val ⦄ := by
  rcases shape with none | ⟨filter,one⟩
  · subst choices; exact untargeted targets
  · subst choices; exact targeted targets filter capacity

#print axioms selected
#print axioms untargeted
#print axioms targeted
#print axioms singles
end ActivatedTargets
