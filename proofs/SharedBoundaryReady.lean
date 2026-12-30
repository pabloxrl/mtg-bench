import SharedCleanupReady
import SharedAdvanceReady
import SharedBoundaryEffect
import SharedPassAdvance

open Aeneas Aeneas.Std mtg_engine
namespace SharedBoundaryReady
open SharedDecisionReady ActivatedBoundaryEffect

theorem other_phase (g : Game) (damage : g.phase ≠ .Damage) (cleanup : g.phase ≠ .Cleanup) : Ready g :=
  ⟨fun h => False.elim (damage h),fun h => False.elim (cleanup h)⟩

theorem effect (g r : Game) (compatible : InteractionControl.Window g)
    (priority : InteractionInvariant.HasPriority g)
    (notBlockers : g.priority_point ≠ some .AfterBlockers)
    (notFirst : g.priority_point ≠ some .AfterFirstDamage)
    (h : Effect g r) : Ready r := by
  cases point : g.priority_point with
  | none =>
    have phase : g.phase = .Main1 ∨ g.phase = .Main2 := by
      simpa [InteractionInvariant.HasPriority,point] using priority
    simp only [Effect,point] at h
    split at h
    · subst r
      exact other_phase _ (by simp [opened]) (by simp [opened])
    · subst r
      apply other_phase _ <;> rcases phase with p | p <;> simp [opened,p]
  | some window =>
    cases window <;> simp only [Effect,point] at h
    case AfterBlockers => exact False.elim (notBlockers point)
    case AfterFirstDamage => exact False.elim (notFirst point)
    case Upkeep =>
      split at h
      · subst r
        exact other_phase _ (by simp) (by simp)
      · obtain ⟨drawn,draw,state⟩ := h
        have main : drawn.phase = .Main1 := by
          rcases draw with ⟨_,rfl⟩ | ⟨library,hand,c,_,_,rfl⟩ <;> rfl
        rw [state]
        split <;> apply other_phase _ <;> simp [opened,main]
    case Draw | BeginningCombat | EndCombat =>
      subst r
      exact other_phase _ (by simp) (by simp)
    case AfterAttackers =>
      split at h
      · subst r
        have phase : g.phase = .Attack := by simpa [InteractionControl.Window,point] using compatible
        exact other_phase _ (by simp [opened,phase]) (by simp [opened,phase])
      · subst r
        exact other_phase _ (by simp) (by simp)
    case AfterDamage =>
      subst r
      constructor
      · intro _ empty
        simp [opened] at empty
      · intro cleanup
        have phase : g.phase = .Damage := by simpa [InteractionControl.Window,point] using compatible
        simp [opened,phase] at cleanup
    case EndStep => exact SharedCleanupReady.effect _ r rfl h

@[step] theorem passes (decks : Fin 2 → cards.Deck) (g : Game)
    (before : SharedGlobal.Live decks g) (priority : InteractionInvariant.HasPriority g)
    (live : g.outcome = none) (actions : alloc.vec.Vec Action)
    (menu : Game.legal_actions g = .ok actions) (member : Action.Pass ∈ actions.val)
    (passed : g.priority.passed = true) (empty : g.stack.val = [])
    (notBlockers : g.priority_point ≠ some .AfterBlockers)
    (notFirst : g.priority_point ≠ some .AfterFirstDamage) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Ready r.2 ⦄ := by
  have pending := TriggerMenu.ordinary_empty g actions .Pass live menu member (by simp [TriggerMenu.PlacementChoice])
  have holder := before.state.protocol.ordinary (SharedProtocol.empty g.triggers pending) priority
  apply SharedPassAdvance.advances g actions Ready live menu member holder passed
    (by simp [alloc.vec.Vec.length,empty])
  intro pool zero
  apply WP.spec_mono (SharedBoundaryEffect.advances decks g before live priority empty notBlockers notFirst pool zero)
  intro r h
  exact SharedAdvanceReady.normalized r (effect (ActivatedWindowFrames.cleared g pool) r
    before.flow.compatible.window priority notBlockers notFirst h)

#print axioms other_phase
#print axioms effect
#print axioms passes
end SharedBoundaryReady
