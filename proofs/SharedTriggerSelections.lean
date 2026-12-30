import TriggerMenu
import SharedTargets

open Aeneas Aeneas.Std mtg_engine
namespace SharedTriggerSelections
open SpellTargets
noncomputable section

def choices (g : Game) (index : Usize) (program : spells.Program) (selections : List Targets) : List Action :=
  (selections.filter (choicesLegal g program.targets)).map (Action.PlaceTrigger index)

theorem bound (g : Game) (index : Usize) (program : spells.Program) (selections : List Targets) :
    (choices g index program selections).length ≤ selections.length := by
  simp only [choices,List.length_map]
  exact List.length_filter_le _ _

@[step] theorem refines (g : Game) (index : Usize) (program : spells.Program)
    (selections : alloc.vec.Vec Targets) (actions : alloc.vec.Vec Action) (ready : SharedTargets.Ready g)
    (capacity : actions.length + selections.length < Usize.max) :
    TriggerMenu.selectionLoop g index program selections actions false 0#usize ⦃ r =>
      r.1.val = actions.val ++ choices g index program selections.val ∧
      r.2 = !(choices g index program selections.val).isEmpty ⦄ := by
  unfold TriggerMenu.selectionLoop triggers.Game.trigger_actions_loop0_loop0
  apply loop.spec_decr_nat
    (fun x => selections.length - x.2.2.val)
    (fun x => x.2.2.val ≤ selections.length ∧
      x.1.val = actions.val ++ choices g index program (selections.val.take x.2.2.val) ∧
      x.2.1 = !(choices g index program (selections.val.take x.2.2.val)).isEmpty)
  · rintro ⟨cur,found,j⟩ ⟨inside,current,seen⟩
    dsimp only at inside current seen
    have room : cur.length + (selections.length - j.val) < Usize.max := by
      have b := bound g index program (selections.val.take j.val)
      have t := List.length_take_le j.val selections.val
      have len := congrArg List.length current
      simp only [List.length_append] at len
      change cur.val.length + (selections.val.length - j.val) < Usize.max
      change actions.val.length + selections.val.length < Usize.max at capacity
      change j.val ≤ selections.val.length at inside
      omega
    unfold triggers.Game.trigger_actions_loop0_loop0.body
    by_cases next : j < alloc.vec.Vec.len selections
    · have hj : j.val < selections.val.length := by scalar_tac
      simp only [next,↓reduceIte]
      step as ⟨target,selected⟩
      step with SharedTargets.choices_refines g program target ready as ⟨legal,checked⟩
      have extended : choices g index program (selections.val.take (j.val + 1)) =
          choices g index program (selections.val.take j.val) ++
          (if choicesLegal g program.targets target then [Action.PlaceTrigger index target] else []) := by
        unfold choices
        rw [List.take_add_one,List.getElem?_eq_getElem hj]
        simp only [Option.toList_some,List.filter_append,List.filter_cons,List.filter_nil,List.map_append]
        rw [selected]
        split <;> simp_all
      rw [checked]
      split_ifs with accepted
      · step as ⟨pushed,push⟩
        step as ⟨inc,increment⟩
        refine ⟨by scalar_tac,?_,?_ ,by scalar_tac⟩
        · simpa only [increment,extended,accepted,↓reduceIte,current,List.append_assoc] using push
        · simp [increment,extended,accepted]
      · step as ⟨inc,increment⟩
        refine ⟨by scalar_tac,?_,?_,by scalar_tac⟩
        · simpa [increment,extended,accepted] using current
        · simpa [increment,extended,accepted] using seen
    · simp only [next,↓reduceIte,WP.spec_ok]
      have last : j.val = selections.length := by scalar_tac
      simpa [last] using And.intro current seen
  · simp [choices]

#print axioms refines
end
end SharedTriggerSelections
