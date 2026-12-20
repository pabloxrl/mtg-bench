import InteractionControl
import InteractionResolutionInvariant
import InteractionPriorityActions
import InteractionEndCombatInvariant
import InteractionResumeInvariant
import InteractionBlockBoundary
import InteractionUpkeep
import InteractionDeclare
import InteractionEndStep

open Aeneas Aeneas.Std mtg_engine
namespace InteractionPriorityInvariant

/-- Every empty-stack second pass is checked at its actual window. -/
@[step] theorem closes {decks g} (h : TurnPreserve.Inv decks g)
    (window : InteractionControl.Window g) (priority : InteractionInvariant.HasPriority g)
    (live : g.outcome = none) (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ TurnPreserve.Inv decks r.2 ⦄ := by
  have stage := InteractionControl.priority_phase window priority
  cases point : g.priority_point with
  | none =>
    have phase : g.phase = .Main1 ∨ g.phase = .Main2 := by
      simpa [InteractionInvariant.HasPriority,point] using priority
    rcases phase with phase | phase
    · exact TurnPass.pass_main1 h phase point live passed empty
    · apply WP.spec_mono (TurnPass.pass_main2 h phase point live passed empty)
      exact fun _ hr => ⟨hr.1,hr.2.1⟩
  | some w =>
    cases w <;> simp only [InteractionControl.Window,point] at window
    case Upkeep =>
      by_cases first : g.turn = 1#u16
      · apply WP.spec_mono (InteractionUpkeep.enter_main h window (Or.inl ⟨point,first⟩) live passed empty)
        exact fun _ hr => ⟨hr.1,hr.2.1⟩
      · apply WP.spec_mono (InteractionUpkeep.accepted h window point live first passed empty)
        exact fun _ hr => ⟨hr.1,hr.2.1⟩
    case Draw =>
      apply WP.spec_mono (InteractionUpkeep.enter_main h window (Or.inr point) live passed empty)
      exact fun _ hr => ⟨hr.1,hr.2.1⟩
    case BeginningCombat =>
      apply WP.spec_mono (InteractionDeclare.beginning h window point live passed empty)
      exact fun _ hr => ⟨hr.1,hr.2.1⟩
    case AfterAttackers =>
      apply WP.spec_mono (InteractionDeclare.after_attackers h window point live passed empty)
      exact fun _ hr => ⟨hr.1,hr.2.1⟩
    case AfterBlockers => exact InteractionBlockBoundary.accepted h window point live passed empty
    case AfterFirstDamage => exact InteractionResumeInvariant.accepted h window.1 point window.2 live passed empty
    case AfterDamage => exact InteractionEndCombatInvariant.after_damage h stage point live passed empty
    case EndCombat => exact InteractionEndCombatInvariant.end_combat h stage point live passed empty
    case EndStep =>
      apply WP.spec_mono (InteractionEndStep.accepted h window point live passed empty)
      exact fun _ hr => ⟨hr.1,hr.2.1⟩

/-- Complete actual priority-menu safety, including responses, both kinds of
    pass, LIFO resolution and every empty-stack turn/combat boundary. -/
@[step] theorem accepted {decks g} (h : TurnPreserve.Inv decks g)
    (window : InteractionControl.Window g) (priority : InteractionInvariant.HasPriority g)
    (live : g.outcome = none) (actions : alloc.vec.Vec Action)
    (menu : Game.legal_actions g = .ok actions) (action : Action) (member : action ∈ actions.val) :
    Game.apply g g.actor action ⦃ r => r.1 = .Ok () ∧ TurnPreserve.Inv decks r.2 ⦄ := by
  have stage := InteractionControl.priority_phase window priority
  by_cases pass : action = .Pass
  · subst action
    cases passed : g.priority.passed with
    | false =>
      apply WP.spec_mono (InteractionWaitInvariant.passes h stage priority live passed)
      exact fun _ hr => ⟨hr.1,hr.2.1⟩
    | true =>
      by_cases empty : g.stack.val = []
      · exact closes h window priority live passed empty
      · exact InteractionResolutionInvariant.accepted h stage priority live passed
          (by simpa [alloc.vec.Vec.length] using List.length_pos_iff.mpr empty)
  · exact InteractionPriorityActions.accepted_nonpass h stage priority live actions menu action member pass

end InteractionPriorityInvariant
