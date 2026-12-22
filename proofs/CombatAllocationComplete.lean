import CombatAllocationPlan
import ActivatedAllocationCanonical

open Aeneas Aeneas.Std mtg_engine
namespace CombatAllocationPlan
open CombatReach

abbrev Resolved := AdvancedAllocationTargets.Resolved
abbrev Finished := ActivatedAllocationPlan.Finished
abbrev LegalPlan := ActivatedAllocationPlan.Plan
abbrev NormalPlan := ActivatedAllocationPlan.NormalPlan
abbrev CombatResolved := AdvancedAllocationTargets.CombatResolved

/-- Every legal matrix, including player-directed damage, is expressible within
    a step. Only the player column requires lethal allocation to each blocker. -/
theorem complete {decks g t} (h : ActivatedAllocationPlan.State decks g)
    (hp : g.phase = .Damage) (point : g.priority_point = none)
    (holder : g.priority.holder = g.active) (ho : g.outcome = none) (ht : Fits g t) :
    Bounded Game.apply 201 g (fun r => ActivatedAllocationPlan.State decks r ∧ Resolved g t r) :=
  ActivatedAllocationPlan.complete h hp point holder ho ht

/-- The second matrix is selected for the actual surviving normal-step state. -/
theorem complete_combat {decks g t} (h : ActivatedAllocationPlan.State decks g)
    (hp : g.phase = .Damage) (point : g.priority_point = none)
    (holder : g.priority.holder = g.active) (ho : g.outcome = none) (ht : Fits g t)
    (normal : Game → Target) (hnormal : NormalPlan decks normal) :
    Bounded Game.apply 408 g (fun r => ActivatedAllocationPlan.State decks r ∧ CombatResolved g t normal r) :=
  ActivatedAllocationPlan.complete_combat h hp point holder ho ht normal hnormal

/-- FinishBlocks opens priority; explicit passes initialize the snapshot and complete at most two matrices.
    No blocker ordering or toughness cap is imposed on blocker assignments. -/
theorem finish_complete {decks g} (h : ActivatedAllocationPlan.State decks g)
    (hp : g.phase = .Block) (point : g.priority_point = none)
    (protocol : g.priority = ⟨g.active,g.active,false⟩) (ho : g.outcome = none)
    (plan : Game → Target) (hplan : LegalPlan decks plan) :
    Bounded Game.apply 411 g (fun r => ActivatedAllocationPlan.State decks r ∧ Finished g plan r ∧ r.phase = .Main2) :=
  ActivatedAllocationPlan.finish_complete h hp point protocol ho plan hplan

theorem finish_canonical {decks g} (h : ActivatedAllocationPlan.State decks g)
    (hp : g.phase = .Block) (point : g.priority_point = none)
    (protocol : g.priority = ⟨g.active,g.active,false⟩) (ho : g.outcome = none) :
    Bounded Game.apply 411 g (fun r => ActivatedAllocationPlan.State decks r ∧
      Finished g ActivatedAllocationPlan.canonical r ∧ r.phase = .Main2) :=
  ActivatedAllocationPlan.finish_canonical h hp point protocol ho

end CombatAllocationPlan
