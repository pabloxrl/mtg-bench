import Mulligan
import TriggerPlacement

open Aeneas Aeneas.Std mtg_engine

namespace OpeningActions
deriving instance DecidableEq for interaction.ManaPool

private theorem scalar_compare (x y : U16) :
    (do let b ← liftFun2 core.cmp.impls.PartialEqU16.ne x y; .ok (decide (¬ b = true))) = .ok (decide (x = y)) := by
  by_cases h : x = y
  · subst y
    simp [core.cmp.PartialEqU16, core.cmp.impls.PartialEqU16.ne, lift]
  · have hv : x.val ≠ y.val := by intro he; apply h; scalar_tac
    simp [core.cmp.PartialEqU16, core.cmp.impls.PartialEqU16.ne, lift, h, hv]

private theorem scalar_list_eq (xs ys : List U16) (hlen : xs.length = ys.length) :
    List.allM (fun (x, y) => Result.ok (decide (x = y))) (xs.zip ys) =
      Result.ok (decide (xs = ys)) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [List.allM, pure_tc_eq]
  | cons x xs ih =>
    cases ys with
    | nil => simp_all
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      by_cases h : x = y <;> simp [List.allM, pure_tc_eq, ih ys hlen, h]

@[simp] theorem mana_eq (a b : interaction.ManaPool) :
    interaction.ManaPool.Insts.CoreCmpPartialEqManaPool.eq a b = .ok (decide (a = b)) := by
  unfold interaction.ManaPool.Insts.CoreCmpPartialEqManaPool.eq core.array.equality.PartialEqArray.eq
  have hlen : a.amounts.val.length = b.amounts.val.length := by simp
  simp only [Array.length, hlen, ↓reduceIte]
  have hcmp : (fun xy : U16 × U16 => do
      let b ← liftFun2 core.cmp.impls.PartialEqU16.ne xy.1 xy.2
      Result.ok (decide (¬ b = true))) =
      (fun xy : U16 × U16 => Result.ok (decide (xy.1 = xy.2))) := by
    funext xy
    exact scalar_compare xy.1 xy.2
  have hm := congrArg (fun f : U16 × U16 → Result Bool => List.allM f (a.amounts.val.zip b.amounts.val)) hcmp
  apply Eq.trans hm
  have hl := scalar_list_eq a.amounts.val b.amounts.val hlen
  dsimp only at hl
  apply Eq.trans hl
  congr 2
  cases a; cases b
  simp [Array.eq_iff]

deriving instance DecidableEq for Player
deriving instance DecidableEq for Target
deriving instance DecidableEq for Targets

@[simp] theorem target_eq (a b : Target) :
    Target.Insts.CoreCmpPartialEqTarget.eq a b = .ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [Target.Insts.CoreCmpPartialEqTarget.eq, Target.read_discriminant,
      Player.Insts.CoreCmpPartialEqPlayer.eq, Player.read_discriminant,
      lift, core.cmp.impls.PartialEqU8.eq]
  all_goals cases ‹Player› <;> cases ‹Player› <;> simp

@[simp] theorem targets_eq (a b : Targets) :
    Targets.Insts.CoreCmpPartialEqTargets.eq a b = .ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [Targets.Insts.CoreCmpPartialEqTargets.eq, Targets.read_discriminant]
  all_goals split_ifs <;> simp_all

deriving instance DecidableEq for Action

@[simp] theorem action_eq (a b : Action) :
    Action.Insts.CoreCmpPartialEqAction.eq a b = .ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [Action.Insts.CoreCmpPartialEqAction.eq, Action.read_discriminant,
      lift, core.cmp.impls.PartialEqUsize.eq, core.cmp.impls.PartialEqU8.eq, mana_eq,
      targets_eq]
  all_goals split_ifs <;> simp_all

@[step] theorem mulligan_menu_spec (g : Game)
    (hp : g.phase = .Mulligan) (ho : g.outcome = none) (hw : g.priority_point = none)
    (ht : g.triggers.pending.val = []) :
    Game.legal_actions g ⦃ v =>
      v.val = (if (TwoDeck.atPlayer g.mulligans (TwoDeck.player g.actor)).val < 7
        then [.Keep, .Mulligan, .Concede] else [.Keep, .Concede]) ⦄ := by
  unfold Game.legal_actions
  simp [ho, hw, core.option.Option.is_some]
  step with TriggerPlacement.empty_actor g.triggers ht as ⟨actor, empty⟩
  simp only [empty, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, bind_ok]
  unfold Game.decision_actions
  rw [Foundation.player_index_refines]
  cases ha : g.actor <;> simp only [bind_ok, hp]
  all_goals
    step
    step
    step
    split_ifs
    all_goals first | (step; step; simp_all [TwoDeck.atPlayer, TwoDeck.player]) |
      (step; simp_all [TwoDeck.atPlayer, TwoDeck.player])
  all_goals omega

theorem contains_refines (xs : Slice Action) (a : Action) :
    core.slice.Slice.contains Action.Insts.CoreCmpPartialEqAction xs a =
      .ok (decide (a ∈ xs.val)) := by
  unfold core.slice.Slice.contains
  change List.anyM (Action.Insts.CoreCmpPartialEqAction.eq a) xs.val = _
  generalize xs.val = l
  induction l with
  | nil => simp [List.anyM, pure_tc_eq]
  | cons x l ih =>
    by_cases h : a = x <;> simp [List.anyM, action_eq, ih, h, pure_tc_eq]

def index (n : Nat) : Usize := ⟨BitVec.ofNat _ n⟩
@[simp] theorem index_val (i : Usize) : index i.val = i := by
  cases i
  simp [index, UScalar.val]

def bottoms (n : Nat) : List Action := (List.range n).map (fun i => .Bottom (index i))

@[step] theorem bottom_menu_loop_spec (seat : Seat) (hbound : seat.hand.length ≤ 7) :
    Game.decision_actions_loop0 seat (alloc.vec.Vec.new Action) 0#usize ⦃ r =>
      r.val = bottoms seat.hand.length ⦄ := by
  unfold Game.decision_actions_loop0
  apply loop.spec_decr_nat
    (fun x => seat.hand.length - x.2.val)
    (fun x => x.2.val ≤ seat.hand.length ∧ x.1.val = bottoms x.2.val)
  · rintro ⟨actions, i⟩ ⟨hi, ha⟩
    dsimp only at hi ha
    have hl : actions.length = i.val := by
      change actions.val.length = i.val
      simp [ha, bottoms]
    unfold Game.decision_actions_loop0.body
    by_cases hc : i < alloc.vec.Vec.len seat.hand
    · simp only [hc, ↓reduceIte]
      step
      step
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      simp [actions1_post, ha, i2_post, bottoms, List.range_succ]
    · simp only [hc, ↓reduceIte, WP.spec_ok]
      have heq : i.val = seat.hand.length := by scalar_tac
      simpa [heq] using ha
  · simp [bottoms]

@[step] theorem bottom_menu_spec (g : Game)
    (hp : g.phase = .Bottom) (ho : g.outcome = none) (hw : g.priority_point = none)
    (hbound : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).hand.length ≤ 7)
    (ht : g.triggers.pending.val = []) :
    Game.legal_actions g ⦃ v =>
      v.val = bottoms (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).hand.length ++ [.Concede] ⦄ := by
  unfold Game.legal_actions
  simp [ho, hw, core.option.Option.is_some]
  step with TriggerPlacement.empty_actor g.triggers ht as ⟨actor, empty⟩
  simp only [empty, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, bind_ok]
  unfold Game.decision_actions
  rw [Foundation.player_index_refines]
  cases ha : g.actor <;> simp only [bind_ok, hp]
  all_goals
    simp [ha, TwoDeck.atPlayer, TwoDeck.player] at hbound ⊢
    step
    step
    step
    all_goals simp_all [bottoms]
  all_goals scalar_tac

end OpeningActions
