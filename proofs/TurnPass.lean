import TurnAPI
import TurnBudget
import TurnClock
import CombatEntry

open Aeneas Aeneas.Std mtg_engine
namespace TurnPass
open TurnCleanup TurnPreserve

theorem preserves {decks g r} (h : Inv decks g) (hp : g.phase = .Main2) (ho : g.outcome = none)
    (he : Effect {g with phase := .Cleanup} r) : Inv decks r := by
  have ht := TurnState.live_turn_bound h.draws (by simp [TwoDeck.abstract,ho])
  have hbudget := TurnBudget.effect_budget (g := {g with phase := .Cleanup}) ho he h.draws h.budget
  have hc : TwoDeck.LifeClock (TwoDeck.abstract {g with phase := .Cleanup}) := by
    simpa [TwoDeck.LifeClock,TwoDeck.abstract,TwoDeck.lifeCeiling,
      TwoDeck.combatAllowance,TwoDeck.phase,hp] using h.clock
  have hclock := TurnClock.effect (g := {g with phase := .Cleanup}) rfl h.valid.2.2.2.2.1 hc he
  refine ⟨⟨?_,hbudget.2,hclock⟩,hbudget.1⟩
  have hsphase : seatAt {g with phase := .Cleanup} g.active = seatAt g g.active := rfl
  by_cases hlarge : 7 < (seatAt g g.active).hand.length
  · have heq : r = {g with phase := .Cleanup} := by simpa only [Effect, hsphase, if_pos hlarge] using he
    rw [heq]
    apply TurnState.restage_valid h.valid (Or.inl (by simp [TwoDeck.abstract,TwoDeck.phase,hp]))
      (by simp [TwoDeck.abstract,ho]) .cleanup (Or.inr rfl)
    intro _
    simpa [TwoDeck.abstract,TwoDeck.seat,seatAt] using hlarge
  · have he' : Effect g r := by simpa only [Effect, hsphase, if_neg hlarge] using he
    exact advanced_valid h.toInv (Or.inl hp) ho ht hlarge he'

theorem pass_main2 {decks g} (h : Inv decks g) (hp : g.phase = .Main2) (ho : g.outcome = none) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ∧
      Effect {g with phase := .Cleanup} r.2 ⦄ := by
  have ht := TurnState.live_turn_bound h.draws (by simp [TwoDeck.abstract,ho])
  have hb : ∀ p, (seatAt g p).board.length ≤ 40 := by
    intro p
    simpa [TwoDeck.abstract,TwoDeck.seat,seatAt] using (h.valid.1 (TwoDeck.player p)).2.2.2.2.2.1
  have hh : ∀ p, (seatAt g p).hand.length ≤ 40 := by
    intro p
    simpa [TwoDeck.abstract,TwoDeck.seat,seatAt] using (h.valid.1 (TwoDeck.player p)).2.2.1
  have hl : ∀ p, (seatAt g p).library.length ≤ 40 := by
    intro p
    simpa [TwoDeck.abstract,TwoDeck.seat,seatAt] using (h.valid.1 (TwoDeck.player p)).2.2.2.1
  apply WP.spec_mono (TurnAPI.pass_main2 g (DeploymentInvariant.domain h.toInv (Or.inr hp) ho) hp hb hh hl ht)
  rintro ⟨result,r⟩ ⟨hok,he⟩
  refine ⟨hok,?_,he⟩
  exact preserves h hp ho he

theorem pass_main1 {decks g} (h : Inv decks g) (hp : g.phase = .Main1) (ho : g.outcome = none) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (CombatInvariant.enter_attack g (DeploymentInvariant.domain h.toInv (Or.inl hp) ho) hp)
  rintro ⟨result,r⟩ ⟨hok,rfl⟩
  refine ⟨hok,⟨?_,h.budget,?_⟩,h.draws⟩
  · exact CombatState.enter_attack_valid h.valid (by simp [TwoDeck.abstract,TwoDeck.phase,hp])
      (by simp [TwoDeck.abstract,ho])
  · simpa [TwoDeck.LifeClock,TwoDeck.abstract,TwoDeck.lifeCeiling,
      TwoDeck.combatAllowance,TwoDeck.phase,hp] using h.clock

end TurnPass
