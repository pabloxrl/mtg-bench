import SharedWindowEffects
import SharedBoundarySpec
import SharedDeclarationSpec
import SharedAssignmentSpec
import SharedDiscardSpec

open Aeneas Aeneas.Std mtg_engine
namespace SharedActionEffect

/-- Independent, exact effects for every public action family. Menu legality
and initialized conditions are proved separately; this relation never calls
Game.apply or substitutes a second executable engine. -/
def Effect (g : Game) (action : Action) (r : Game) : Prop :=
  match action with
  | .Keep => OpeningTransition.DeclarationEffect g false r
  | .Mulligan => OpeningTransition.DeclarationEffect g true r
  | .Bottom i => OpeningTransition.BottomEffect g i r
  | .Attack id => SharedDeclarationSpec.Attack g id r
  | .Block blocker attacker => SharedDeclarationSpec.Block g blocker attacker r
  | .FinishAttacks => r = {g with actor := g.active,priority_point := some .AfterAttackers,priority := ⟨g.active,g.active,false⟩}
  | .FinishBlocks => r = {g with actor := g.active,priority_point := some .AfterBlockers,priority := ⟨g.active,g.active,false⟩}
  | .Assign attacker blocker => SharedAssignmentSpec.Blocker g attacker blocker r
  | .AssignPlayer attacker => SharedAssignmentSpec.Player g attacker r
  | .Discard i => SharedDiscardSpec.Effect g i r
  | .Concede => r = {g with outcome := some ⟨some (Foundation.other g.actor),.Concession⟩}
  | .Pass => if g.priority.passed = true ∧ g.stack.val = [] then SharedBoundarySpec.Effect g r
      else SharedWindowEffects.Effect g action r
  | _ => SharedWindowEffects.Effect g action r

theorem window_effect (g r : Game) (action : Action) (h : SharedWindowEffects.Effect g action r)
    (inside : action = .Pass → ¬ (g.priority.passed = true ∧ g.stack.val = [])) : Effect g action r := by
  cases action <;> simp only [SharedWindowEffects.Effect] at h
  all_goals try contradiction
  all_goals first | exact h | simpa [Effect,inside,SharedWindowEffects.Effect] using h

@[step] theorem window (decks : Fin 2 → cards.Deck) (g : Game) (before : SharedGlobal.Live decks g)
    (live : g.outcome = none) (action : Action) (actions : alloc.vec.Vec Action)
    (menu : Game.legal_actions g = .ok actions) (member : action ∈ actions.val)
    (within : SharedWindowHistory.Within g action) :
    Game.apply g g.actor action ⦃ r => Effect g action r.2 ⦄ := by
  have inside : action = .Pass → ¬ (g.priority.passed = true ∧ g.stack.val = []) := by
    intro equal
    subst action
    have batch := TriggerMenu.ordinary_empty g actions .Pass live menu member (by simp [TriggerMenu.PlacementChoice])
    have owner := SharedProtocol.empty g.triggers batch
    have ordinary := within.2.resolve_left (by simp [owner])
    rcases ordinary.2 rfl with waiting | nonempty
    · simp [waiting]
    · intro empty
      simp [alloc.vec.Vec.length,empty.2] at nonempty
  apply WP.spec_mono (SharedWindowEffects.accepted decks g before live action actions menu member within)
  exact fun r h => window_effect g r.2 action h inside

#print axioms window_effect
#print axioms window
end SharedActionEffect
