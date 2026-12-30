import ActivatedTargets
import SpellActionFilter

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedMenu

def legal (g : Game) (effect : activated.Effect) (targets : Targets) : Result Bool :=
  match effect with
  | .Mana _ _ => .ok true
  | .Program program => spells.Game.program_targets_legal g program targets

def choices (source : U8) (payment : interaction.ManaPool) (accepted : Targets → Bool)
    (targets : List Targets) : List Action :=
  (targets.filter accepted).map (Action.Activate source payment)

def appendLoop (g : Game) (source : Permanent) (effect : activated.Effect)
    (payments : alloc.vec.Vec interaction.ManaPool) (j : Usize)
    (selections : alloc.vec.Vec Targets) (actions : alloc.vec.Vec Action) (index : Usize) :=
  activated.Game.add_activation_actions_loop0_loop0_loop0 g.seats g.active g.actor g.turn g.phase g.rng g.next_id g.land_played g.priority_point g.mana g.stack g.triggers g.priority g.combat g.first_damage_step g.early_participants g.kept g.declarations g.mulligans g.bottom g.outcome
    actions source effect payments j selections index

@[step] theorem append_refines (g : Game) (source : Permanent) (effect : activated.Effect)
    (payments : alloc.vec.Vec interaction.ManaPool) (j : Usize)
    (selections : alloc.vec.Vec Targets) (actions : alloc.vec.Vec Action)
    (accepted : Targets → Bool) (index : j.val < payments.length)
    (capacity : actions.length + selections.length < Usize.max)
    (checks : ∀ t ∈ selections.val, legal g effect t ⦃ r => r = accepted t ⦄) :
    appendLoop g source effect payments j selections actions 0#usize ⦃ r =>
      r.1.val = actions.val ++ choices source.id payments.val[j.val] accepted selections.val ∧ r.2 = source ⦄ := by
  unfold appendLoop activated.Game.add_activation_actions_loop0_loop0_loop0
  apply loop.spec_decr_nat
    (fun x => selections.length - x.2.2.val)
    (fun x => x.2.1 = source ∧ x.2.2.val ≤ selections.length ∧
      x.1.val = actions.val ++ choices source.id payments.val[j.val] accepted (selections.val.take x.2.2.val))
  · rintro ⟨cur, actual, k⟩ ⟨same, hk, he⟩
    dsimp only at same
    subst actual
    dsimp only at hk he
    have bound : cur.length ≤ actions.length + k.val := by
      change cur.val.length ≤ actions.val.length + k.val
      rw [he, List.length_append]
      simp only [choices,List.length_map]
      have hf := List.length_filter_le accepted (selections.val.take k.val)
      have ht := List.length_take_le k.val selections.val
      omega
    unfold activated.Game.add_activation_actions_loop0_loop0_loop0.body
    by_cases hlt : k < alloc.vec.Vec.len selections
    · have hidx : k.val < selections.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨target, ht⟩
      have member : target ∈ selections.val := by rw [ht]; exact List.getElem_mem _
      have check := checks target member
      change (do let ok ← legal g effect target; _) ⦃ r => _ ⦄
      step with check as ⟨isLegal, hlegal⟩
      rw [hlegal]
      have advance : choices source.id payments.val[j.val] accepted (selections.val.take (k.val + 1)) =
          choices source.id payments.val[j.val] accepted (selections.val.take k.val) ++
          (if accepted target then [.Activate source.id payments.val[j.val] target] else []) := by
        rw [List.take_add_one,List.getElem?_eq_getElem hidx,← ht]
        simp only [choices,Option.toList_some,List.filter_append,List.filter_cons,
          List.filter_nil,List.map_append,List.map_cons,List.map_nil]
        cases accepted target <;> simp
      cases ha : accepted target
      · simp only [ha,Bool.false_eq_true,↓reduceIte,bind_ok]
        step as ⟨next,hn⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hn, advance]
        simpa [ha] using he
      · simp only [ha,↓reduceIte]
        step as ⟨payment,hpayment⟩
        step as ⟨nextActions,hnext⟩
        step as ⟨next,hn⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hn,advance]
        simpa [ha,he,hpayment,List.append_assoc] using hnext
    · simp only [hlt,↓reduceIte,WP.spec_ok]
      have done : k.val = selections.length := by scalar_tac
      simpa [done] using And.intro he (show source = source from rfl)
  · simp [choices]

noncomputable def accepted (g : Game) (effect : activated.Effect) (targets : Targets) : Bool :=
  match effect with
  | .Mana _ _ => true
  | .Program program => SpellTargets.choicesLegal g program.targets targets

@[step] theorem legal_checked (g : Game) (effect : activated.Effect) (targets : Targets)
    (ready : SpellTargets.Ready g) :
    legal g effect targets ⦃ r => r = accepted g effect targets ⦄ := by
  cases effect with
  | Mana kind amount => simp [legal,accepted,WP.spec_ok]
  | Program program => exact SpellTargets.choices_refines g program targets ready

@[step] theorem append_checked (g : Game) (source : Permanent) (effect : activated.Effect)
    (payments : alloc.vec.Vec interaction.ManaPool) (j : Usize)
    (selections : alloc.vec.Vec Targets) (actions : alloc.vec.Vec Action)
    (index : j.val < payments.length)
    (capacity : actions.length + selections.length < Usize.max)
    (ready : SpellTargets.Ready g) :
    appendLoop g source effect payments j selections actions 0#usize ⦃ r =>
      r.1.val = actions.val ++ choices source.id payments.val[j.val] (accepted g effect) selections.val ∧ r.2 = source ⦄ :=
  append_refines g source effect payments j selections actions (accepted g effect) index capacity
    (fun target _ => legal_checked g effect target ready)

#print axioms append_checked
#print axioms append_refines
end ActivatedMenu
