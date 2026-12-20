import InteractionControlActions
import InteractionControlResolution
import InteractionControlBoundaries

open Aeneas Aeneas.Std mtg_engine
namespace InteractionControlPriority

@[step] theorem accepted {decks g} (h : TurnPreserve.Inv decks g)
    (window : InteractionControl.Window g) (priority : InteractionInvariant.HasPriority g)
    (live : g.outcome = none) (actions : alloc.vec.Vec Action)
    (menu : Game.legal_actions g = .ok actions) (action : Action) (member : action ∈ actions.val) :
    Game.apply g g.actor action ⦃ r => InteractionControlBoundaries.Result r.2 ⦄ := by
  have stage := InteractionControl.priority_phase window priority
  by_cases pass : action = .Pass
  · subst action
    cases passed : g.priority.passed with
    | false =>
      apply WP.spec_mono (InteractionWaitInvariant.passes h stage priority live passed)
      rintro ⟨result,r⟩ ⟨ok,valid,rfl⟩
      exact ⟨InteractionControlFrames.priority window priority ⟨rfl,rfl,rfl⟩,stage.1,stage.2.1⟩
    | true =>
      by_cases empty : g.stack.val = []
      · exact InteractionControlBoundaries.closes h window priority live passed empty
      · exact InteractionControlResolution.accepted h window priority live passed
          (by simpa [alloc.vec.Vec.length] using List.length_pos_iff.mpr empty)
  · exact InteractionControlActions.nonpass h window priority live actions menu action member pass

end InteractionControlPriority
