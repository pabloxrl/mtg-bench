import ActivatedMenu
import SharedTargets

open Aeneas Aeneas.Std mtg_engine
namespace SharedActivatedMenu
open ActivatedMenu
@[step] theorem legal_checked (g : Game) (effect : activated.Effect) (targets : Targets)
    (ready : SharedTargets.Ready g) :
    legal g effect targets ⦃ r => r = accepted g effect targets ⦄ := by
  cases effect with
  | Mana kind amount => simp [legal,accepted,WP.spec_ok]
  | Program program => exact SharedTargets.choices_refines g program targets ready

@[step] theorem append_checked (g : Game) (source : Permanent) (effect : activated.Effect)
    (payments : alloc.vec.Vec interaction.ManaPool) (j : Usize)
    (selections : alloc.vec.Vec Targets) (actions : alloc.vec.Vec Action)
    (index : j.val < payments.length)
    (capacity : actions.length + selections.length < Usize.max)
    (ready : SharedTargets.Ready g) :
    appendLoop g source effect payments j selections actions 0#usize ⦃ r =>
      r.1.val = actions.val ++ choices source.id payments.val[j.val] (accepted g effect) selections.val ∧ r.2 = source ⦄ :=
  append_refines g source effect payments j selections actions (accepted g effect) index capacity
    (fun target _ => legal_checked g effect target ready)


#print axioms append_checked
end SharedActivatedMenu
