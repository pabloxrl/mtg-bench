import Mulligan

open Aeneas Aeneas.Std mtg_engine

namespace OpeningActions
deriving instance DecidableEq for Action

@[simp] theorem action_eq (a b : Action) :
    Action.Insts.CoreCmpPartialEqAction.eq a b = .ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [Action.Insts.CoreCmpPartialEqAction.eq, Action.read_discriminant,
      lift, core.cmp.impls.PartialEqUsize.eq, core.cmp.impls.PartialEqU8.eq]
  all_goals split_ifs <;> simp_all

@[step] theorem mulligan_menu_spec (g : Game)
    (hp : g.phase = .Mulligan) (ho : g.outcome = none) :
    Game.legal_actions g ⦃ v =>
      v.val = (if (TwoDeck.atPlayer g.mulligans (TwoDeck.player g.actor)).val < 7
        then [.Keep, .Mulligan, .Concede] else [.Keep, .Concede]) ⦄ := by
  unfold Game.legal_actions
  simp [ho, core.option.Option.is_some]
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
    Game.legal_actions_loop0 seat (alloc.vec.Vec.new Action) 0#usize ⦃ r =>
      r.val = bottoms seat.hand.length ⦄ := by
  unfold Game.legal_actions_loop0
  apply loop.spec_decr_nat
    (fun x => seat.hand.length - x.2.val)
    (fun x => x.2.val ≤ seat.hand.length ∧ x.1.val = bottoms x.2.val)
  · rintro ⟨actions, i⟩ ⟨hi, ha⟩
    dsimp only at hi ha
    have hl : actions.length = i.val := by
      change actions.val.length = i.val
      simp [ha, bottoms]
    unfold Game.legal_actions_loop0.body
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
    (hp : g.phase = .Bottom) (ho : g.outcome = none)
    (hbound : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).hand.length ≤ 7) :
    Game.legal_actions g ⦃ v =>
      v.val = bottoms (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).hand.length ++ [.Concede] ⦄ := by
  unfold Game.legal_actions
  simp [ho, core.option.Option.is_some]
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
