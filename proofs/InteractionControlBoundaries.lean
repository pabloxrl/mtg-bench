import InteractionControlCombat
import InteractionPriorityInvariant

open Aeneas Aeneas.Std mtg_engine
namespace InteractionControlBoundaries
open InteractionControl

def Result (g : Game) : Prop := Compatible g ∧ g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom

theorem cleanup {g r} (phase : g.phase = .Cleanup) (compatible : Compatible g)
    (effect : TurnCleanup.Effect g r) : Result r := by
  unfold TurnCleanup.Effect InteractionCleanup.Effect at effect
  split at effect
  · subst r
    exact ⟨compatible,by simp [phase]⟩
  · obtain ⟨s0,s1,ready,turn,_,_,_,_,rfl⟩ := effect
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> simp [Window]

@[step] theorem closes {decks g} (h : TurnPreserve.Inv decks g)
    (window : Window g) (priority : InteractionInvariant.HasPriority g)
    (live : g.outcome = none) (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => Result r.2 ⦄ := by
  have stage := InteractionControl.priority_phase window priority
  cases point : g.priority_point with
  | none =>
    have phase : g.phase = .Main1 ∨ g.phase = .Main2 := by
      simpa [InteractionInvariant.HasPriority,point] using priority
    rcases phase with phase | phase
    · apply WP.spec_mono (CombatInvariant.enter_attack g (DeploymentInvariant.domain h.toInv (Or.inl phase) point live) phase passed empty)
      rintro ⟨result,r⟩ ⟨ok,pool,zero,rfl⟩
      refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> simp [Window]
    · apply WP.spec_mono (TurnAPI.pass_main2 g (DeploymentInvariant.domain h.toInv (Or.inr phase) point live) phase passed empty)
      rintro ⟨result,r⟩ ⟨ok,pool,zero,rfl⟩
      refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> simp [Window,phase]
  | some w =>
    cases w <;> simp only [Window,point] at window
    case Upkeep =>
      by_cases first : g.turn = 1#u16
      · apply WP.spec_mono (InteractionUpkeep.enter_main h window (Or.inl ⟨point,first⟩) live passed empty)
        rintro ⟨result,r⟩ ⟨ok,valid,pool,zero,rfl⟩
        refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> simp [Window,InteractionUpkeep.entered,InteractionUpkeep.base]
      · apply WP.spec_mono (InteractionUpkeep.accepted h window point live first passed empty)
        rintro ⟨result,r⟩ ⟨ok,valid,pool,zero,effect⟩
        rcases effect with ⟨library,rfl⟩ | ⟨lib,hand,c,cards,drawn,rfl⟩
        all_goals refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> simp [Window,InteractionUpkeep.failed,InteractionUpkeep.drawn,InteractionUpkeep.base]
    case Draw =>
      apply WP.spec_mono (InteractionUpkeep.enter_main h window (Or.inr point) live passed empty)
      rintro ⟨result,r⟩ ⟨ok,valid,pool,zero,rfl⟩
      refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> simp [Window,InteractionUpkeep.entered,InteractionUpkeep.base]
    case BeginningCombat =>
      apply WP.spec_mono (InteractionDeclare.beginning h window point live passed empty)
      rintro ⟨result,r⟩ ⟨ok,valid,pool,zero,rfl⟩
      refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> simp [Window,InteractionDeclare.attack,InteractionDeclare.base,window]
    case AfterAttackers =>
      apply WP.spec_mono (InteractionDeclare.after_attackers h window point live passed empty)
      rintro ⟨result,r⟩ ⟨ok,valid,pool,zero,effect⟩
      rcases effect with ⟨combat,rfl⟩ | ⟨combat,rfl⟩
      all_goals refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> simp [Window,InteractionDeclare.block,InteractionDeclare.skipped,InteractionDeclare.base,window]
    case AfterBlockers =>
      apply WP.spec_mono (InteractionControlCombat.blockers h window point live passed empty)
      exact fun _ hr => hr.2
    case AfterFirstDamage =>
      apply WP.spec_mono (InteractionControlCombat.resume h window.1 point window.2 live passed empty)
      exact fun _ hr => hr.2
    case AfterDamage =>
      apply WP.spec_mono (InteractionEndCombat.after_damage h.toInv stage point live passed empty)
      rintro ⟨result,r⟩ ⟨ok,pool,zero,rfl⟩
      refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> simp [Window,InteractionEndCombat.ended,window]
    case EndCombat =>
      apply WP.spec_mono (InteractionEndCombat.end_combat h.toInv stage point live passed empty)
      rintro ⟨result,r⟩ ⟨ok,pool,zero,rfl⟩
      refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> simp [Window,InteractionEndCombat.finished]
    case EndStep =>
      apply WP.spec_mono (InteractionEndStep.accepted h window point live passed empty)
      rintro ⟨result,r⟩ ⟨ok,valid,pool,zero,effect⟩
      apply cleanup rfl _ effect
      constructor
      · simp [Window,InteractionEndStep.closed]
      · simp [InteractionEndStep.closed]

end InteractionControlBoundaries
