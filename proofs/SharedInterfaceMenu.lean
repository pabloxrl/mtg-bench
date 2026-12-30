import SharedGlobalDeclarations
import SharedTriggerMenu
import SharedTriggerOrdered
import SharedDamageMenu
import SharedAssignmentSelection
import InterfaceMenuSpec

open Aeneas Aeneas.Std mtg_engine
namespace SharedInterfaceMenu

/-- Exact ordinary and captured choices preserve runtime list order. -/
noncomputable def Menu (g : Game) (actions : List Action) : Prop :=
  if g.outcome.isSome then actions = [] else
  if TriggerOrder.owner g.triggers ≠ none then
    actions = SharedTriggerOrdered.actions g g.actor
  else if g.priority_point.isSome then actions = SharedLegalMenu.menu g else
  match g.phase with
  | .Mulligan => actions = if (TwoDeck.atPlayer g.mulligans (TwoDeck.player g.actor)).val < 7
      then [.Keep,.Mulligan,.Concede] else [.Keep,.Concede]
  | .Bottom => actions = OpeningActions.bottoms (DeploymentAPI.seat g).hand.length ++ [.Concede]
  | .Main1 | .Main2 => actions = SharedLegalMenu.menu g
  | .Attack => actions = SharedAttackAPI.attackMenu g
  | .Block => actions = SharedBlockAPI.blockMenu g
  | .Damage => SharedDamageMenu.Menu g actions
  | .Cleanup => actions = TurnMenus.discards (DeploymentAPI.seat g).hand.length ++ [.Concede]

 theorem empty (g : Game) (owner : TriggerOrder.owner g.triggers = none) : g.triggers.pending.val = [] := by
  classical
  unfold TriggerOrder.owner at owner
  split at owner
  · simp at owner
  · split at owner
    · assumption
    · simp at owner

end SharedInterfaceMenu
