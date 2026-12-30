import TurnAPI
import TurnBudget
import TurnClock
import CombatEntry
import TurnPriorityState

open Aeneas Aeneas.Std mtg_engine
namespace TurnPass
open TurnCleanup TurnPreserve

/-- Cleanup changes seats and turn state while retaining captured trigger ownership. -/
theorem cleanup_triggers {g r : Game} (he : Effect g r) : r.triggers = g.triggers := by
  unfold Effect InteractionCleanup.Effect at he
  split at he
  · subst r
    rfl
  · obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := he
    rfl

theorem preserves {decks g r} (h : Inv decks g) (hp : g.phase = .Main2) (point : g.priority_point = none)
    (holder : g.priority.holder = g.active) (empty : g.stack.val = []) (ho : g.outcome = none)
    (he : Effect {g with phase := .Cleanup} r) : Inv decks r := by
  have ht := TurnState.live_turn_bound h.draws (by simp [TwoDeck.abstract,ho])
  have hbudget := TurnBudget.effect_budget (g := {g with phase := .Cleanup}) ho point he h.draws h.budget
  have hc : TwoDeck.LifeClock (TwoDeck.abstract {g with phase := .Cleanup}) := by
    simpa [TwoDeck.LifeClock,TwoDeck.abstract,TwoDeck.lifeCeiling,
      TwoDeck.combatAllowance,TwoDeck.phase,hp,point] using h.clock
  have hclock := TurnClock.effect (g := {g with phase := .Cleanup}) rfl point h.valid.2.2.2.2.1 hc he
  refine ⟨⟨?_,hbudget.2,hclock,SpellResourceAllocation.cleanup_effect {g with phase := .Cleanup} r
    (SpellResourceAllocation.seats_eq _ _ h.resources rfl) he,(by rw [cleanup_triggers he]; exact h.triggers_empty),DeploymentPlain.cleanup (g := {g with phase := .Cleanup}) h.plain he,h.legacy⟩,hbudget.1,
    SpellBoardTypes.cleanup {g with phase := .Cleanup} r (SpellBoardTypes.seats_eq _ _ h.permanents rfl) he⟩
  have hsphase : seatAt {g with phase := .Cleanup} g.active = seatAt g g.active := rfl
  by_cases hlarge : 7 < (seatAt g g.active).hand.length
  · have heq : r = {g with phase := .Cleanup} := by simpa only [Effect, InteractionCleanup.Effect, hsphase, if_pos hlarge] using he
    rw [heq]
    apply TurnState.restage_valid h.valid (Or.inl (by simp [TwoDeck.abstract,TwoDeck.phase,hp]))
      (by simp [TwoDeck.abstract,ho]) (by simp [TwoDeck.abstract,point])
      (by simp [TwoDeck.abstract,holder]) (by simp [TwoDeck.abstract,empty]) .cleanup (Or.inr rfl)
    intro _
    simpa [TwoDeck.abstract,TwoDeck.seat,seatAt,InteractionCleanup.seatAt] using hlarge
  · have he' : Effect g r := by simpa only [Effect, InteractionCleanup.Effect, hsphase, if_neg hlarge] using he
    exact advanced_valid h.toInv h.permanents (Or.inl hp) ho empty ht hlarge he'

theorem pass_main2 {decks g} (h : Inv decks g) (hp : g.phase = .Main2)
    (point : g.priority_point = none) (ho : g.outcome = none)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ∧ TurnAPI.EndEffect g r.2 ⦄ := by
  apply WP.spec_mono (TurnAPI.pass_main2 g (DeploymentInvariant.domain h.toInv (Or.inr hp) point ho) hp passed empty)
  rintro ⟨result,r⟩ ⟨ok,effect⟩
  obtain ⟨pool,zero,rfl⟩ := effect
  refine ⟨ok,?_,pool,zero,rfl⟩
  have base : TwoDeck.Valid decks (TwoDeck.abstract {g with mana := Array.repeat 2#usize pool}) := h.valid
  have valid := TurnPriorityState.valid base (by simp [TwoDeck.abstract,TwoDeck.phase,hp])
    (by simp [TwoDeck.abstract,ho])
  refine ⟨⟨?_,h.budget,?_,SpellResourceAllocation.seats_eq _ _ h.resources rfl,h.triggers_empty,h.plain,h.legacy⟩,?_,
    SpellBoardTypes.seats_eq _ _ h.permanents rfl⟩
  · simpa [TwoDeck.abstract,TurnPriorityState.endStep,TwoDeck.priorityPoint] using valid
  · simpa [TwoDeck.LifeClock,TwoDeck.abstract,TwoDeck.lifeCeiling,
      TwoDeck.combatAllowance,TwoDeck.phase,TwoDeck.priorityPoint,hp,point] using h.clock
  · simpa [TurnState.DrawBudget,TwoDeck.abstract,TwoDeck.seat,TwoDeck.priorityPoint,point] using h.draws

theorem pass_main1 {decks g} (h : Inv decks g) (hp : g.phase = .Main1)
    (point : g.priority_point = none) (ho : g.outcome = none)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and (CombatInvariant.enter_attack_valid h.toInv hp point ho passed empty)
    (CombatInvariant.enter_attack g (DeploymentInvariant.domain h.toInv (Or.inl hp) point ho) hp passed empty))
  rintro ⟨result,r⟩ ⟨⟨ok,valid⟩,_,pool,zero,frame⟩
  refine ⟨ok,valid,?_,?_⟩
  · rw [frame]
    simpa [TurnState.DrawBudget,TwoDeck.abstract,TwoDeck.seat,TwoDeck.priorityPoint,point] using h.draws
  · rw [frame]
    exact SpellBoardTypes.seats_eq _ _ h.permanents rfl

end TurnPass
