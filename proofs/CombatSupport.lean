import Mana

open Aeneas Aeneas.Std mtg_engine
namespace CombatMenus

theorem contains_ids (xs : Slice U8) (a : U8) :
    core.slice.Slice.contains core.cmp.PartialEqU8 xs a =
      .ok (decide (a ∈ xs.val)) := by
  unfold core.slice.Slice.contains
  change List.anyM (core.cmp.PartialEqU8.eq a) xs.val = _
  generalize xs.val = l
  induction l with
  | nil => simp [List.anyM, pure_tc_eq]
  | cons x l ih =>
    by_cases h : a = x <;> simp [List.anyM, core.cmp.PartialEqU8, ih, h, pure_tc_eq, lift]

@[step] theorem clone_vec {α : Type} (inst : core.clone.Clone α) (v : alloc.vec.Vec α)
    (h : ∀ x ∈ v.val, inst.clone x = .ok x) :
    alloc.vec.CloneVec.clone inst v ⦃ r => r = v ⦄ := by
  unfold alloc.vec.CloneVec.clone
  step with Slice.clone_spec h
  rw [← s_post]

@[step] theorem clone_combat (c : Combat) :
    Combat.Insts.CoreCloneClone.clone c ⦃ r => r = c ⦄ := by
  unfold Combat.Insts.CoreCloneClone.clone
  simp only [core.clone.impls.CloneU8.clone, core.clone.impls.CloneBool.clone, core.clone.impls.CloneU16.clone, lift, bind_ok]
  step with clone_vec core.clone.CloneU8 c.blockers (by intros; rfl)
  step with clone_vec core.clone.CloneU16 c.assigned (by intros; rfl)
  simp_all


end CombatMenus
