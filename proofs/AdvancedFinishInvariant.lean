import AdvancedEarly
import AdvancedPostGame

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedFinishInvariant
open AdvancedResolve AdvancedClock AdvancedCombatData AdvancedAdvance

theorem transition_valid {decks g initial after} (h : CombatInvariant.Inv decks g)
    (hp : g.phase = .Block) (ho : g.outcome = none)
    (hi : initial = {AdvancedGameDomain.prepare g with early_participants := initial.early_participants, first_damage_step := !initial.early_participants.val.isEmpty})
    (ht : Transition initial after) (hl : LifeValid after) : CombatInvariant.Inv decks after := by
  have hd := AdvancedGameDomain.started_domain h hp hi
  have hdata := initialized h hi
  have hnone : initial.outcome = none := by rw [hi]; exact ho
  cases ht with
  | pending i hn => exact AdvancedStart.pending_valid h hp ho hi hn
  | normal first hn hf he =>
    exact AdvancedPostGame.resolution h (Or.inl hp) ho hdata hd.toResolve hd.lands_outside hnone he hl
  | early_terminal first hn hf he hout =>
    exact AdvancedPostGame.resolution h (Or.inl hp) ho hdata hd.toResolve hd.lands_outside hnone he hl
  | early_pending first second i hn hf he hout hr hnext =>
    exact AdvancedEarly.pending_valid h hp ho hi hf he hout hr hnext
  | early_normal first second last hn hf he hout hr hnext heLast =>
    have hs := AdvancedEarly.after_early h hp ho hi hf he hout hr
    exact AdvancedPostGame.resolution h (Or.inl hp) ho hs.data hs.domain hs.outside hs.outcome heLast hl

/-- The actual FinishBlocks API action preserves the entire initialized game
    invariant across early deaths, pruning, pending normal assignments and both
    immediate damage-step resolutions. -/
@[step] theorem finish_blocks_valid {decks g} (h : CombatInvariant.Inv decks g)
    (hp : g.phase = .Block) (ho : g.outcome = none) :
    Game.apply g g.actor .FinishBlocks ⦃ r => r.1 = .Ok () ∧ CombatInvariant.Inv decks r.2 ⦄ := by
  apply WP.spec_mono (AdvancedFinish.finish_blocks h hp ho)
  rintro ⟨result,after⟩ ⟨hok,initial,hearly,hi,ht,hclock⟩
  exact ⟨hok,transition_valid h hp ho hi ht ((abstract_clock after).mp hclock).1⟩

end AdvancedFinishInvariant
