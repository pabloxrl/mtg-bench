import TurnAPI
import CombatAssignMenu

open Aeneas Aeneas.Std mtg_engine
namespace InterfaceMenu

/-- The phase rules, independently specified by the opening, deployment,
    combat and cleanup models. List order is part of the interface contract. -/
noncomputable def Menu (g : Game) (actions : List Action) : Prop :=
  if g.outcome.isSome then actions = [] else
  if g.priority_point.isSome then actions = SpellGameMenu.priority g else
  match g.phase with
  | .Mulligan => actions = if (TwoDeck.atPlayer g.mulligans (TwoDeck.player g.actor)).val < 7
      then [.Keep, .Mulligan, .Concede] else [.Keep, .Concede]
  | .Bottom => actions = OpeningActions.bottoms (DeploymentAPI.seat g).hand.length ++ [.Concede]
  | .Main1 | .Main2 => actions = DeploymentMenus.menu g
  | .Attack => actions = CombatAPI.attackMenu g
  | .Block => actions = CombatAPI.blockMenu g
  | .Damage => CombatAssignMenu.Menu g actions
  | .Cleanup => actions = TurnMenus.discards (DeploymentAPI.seat g).hand.length ++ [.Concede]

/-- The independent ordered menu specifies one list in every state. -/
theorem unique {g a b} (ha : Menu g a) (hb : Menu g b) : a = b := by
  cases outcome : g.outcome <;> cases point : g.priority_point <;> cases phase : g.phase <;>
    simp only [Menu,outcome,point,phase,Option.isSome_none,Option.isSome_some,
      Bool.false_eq_true,↓reduceIte] at ha hb
  all_goals first | exact ha.trans hb.symm | exact CombatAssignMenu.unique ha hb

end InterfaceMenu
