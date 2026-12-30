import TriggerPlacement
import TurnSeats
import OpeningActions

open Aeneas Aeneas.Std mtg_engine
namespace TurnMenus
open OpeningActions

def discards (n : Nat) : List Action := (List.range n).map (fun i => .Discard (index i))

@[step] theorem discard_menu_loop_spec (seat : Seat) (hbound : seat.hand.length ≤ 40) :
    Game.decision_actions_loop10 seat (alloc.vec.Vec.new Action) 0#usize ⦃ r =>
      r.val = discards seat.hand.length ⦄ := by
  unfold Game.decision_actions_loop10
  apply loop.spec_decr_nat
    (fun x => seat.hand.length - x.2.val)
    (fun x => x.2.val ≤ seat.hand.length ∧ x.1.val = discards x.2.val)
  · rintro ⟨actions, i⟩ ⟨hi, ha⟩
    dsimp only at hi ha
    have hl : actions.length = i.val := by
      change actions.val.length = i.val
      simp [ha, discards]
    unfold Game.decision_actions_loop10.body
    by_cases hc : i < alloc.vec.Vec.len seat.hand
    · simp only [hc, ↓reduceIte]
      step
      step
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      simp [actions1_post, ha, i2_post, discards, List.range_succ]
    · simp only [hc, ↓reduceIte, WP.spec_ok]
      have heq : i.val = seat.hand.length := by scalar_tac
      simpa [heq] using ha
  · simp [discards]

@[step] theorem discard_menu_spec (g : Game)
    (hp : g.phase = .Cleanup) (ho : g.outcome = none) (point : g.priority_point = none)
    (hbound : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).hand.length ≤ 40)
    (emptyTriggers : g.triggers.pending.val = []) :
    Game.legal_actions g ⦃ v =>
      v.val = discards (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).hand.length ++ [.Concede] ⦄ := by
  unfold Game.legal_actions
  simp only [ho, point, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, TriggerPlacement.empty_actor_eq _ emptyTriggers, bind_ok]
  unfold Game.decision_actions
  rw [Foundation.player_index_refines]
  cases ha : g.actor <;> simp only [bind_ok, hp]
  all_goals
    simp [ha, TwoDeck.atPlayer, TwoDeck.player] at hbound ⊢
    step
    step
    step
    all_goals simp_all [discards]
  all_goals scalar_tac


end TurnMenus
