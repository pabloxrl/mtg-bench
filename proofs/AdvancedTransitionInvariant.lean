import AdvancedEarly
import AdvancedPostGame

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedTransitionInvariant
open AdvancedResolve AdvancedClock AdvancedCombatData AdvancedAdvance

theorem preserved {decks g initial after} (h : CombatInvariant.Inv decks g)
    (hp : g.phase = .Block ∨ g.phase = .Damage) (ho : g.outcome = none)
    (hd : AdvancedAdvance.Domain initial) (hdata : Data decks g initial)
    (hbasis : AdvancedAllocationDomain.Basis g initial)
    (hnone : initial.outcome = none) (halive : ∀ p, 0 < (seatAt initial p).life.val)
    (he : ∀ c ∈ (TwoDeck.abstract initial).combat, CombatState.Entry (TwoDeck.abstract initial) c)
    (ha : ((TwoDeck.abstract initial).combat.map TwoDeck.Combat.attacker).Nodup)
    (hb : ((TwoDeck.abstract initial).combat.flatMap TwoDeck.Combat.blockers).Nodup)
    (ht : Transition initial after) (hl : LifeValid after) : CombatInvariant.Inv decks after := by
  cases ht with
  | pending i hn =>
    exact AdvancedPendingInvariant.assembled h hp hdata hnone hn
      ((abstract_clock initial).mpr ⟨hl,hd.snapshot⟩) he ha hb halive
  | normal first hn hf heffect =>
    exact AdvancedPostGame.resolution h hp ho hdata hd.toResolve hd.lands_outside hnone heffect hl
  | early_terminal first hn hf heffect hout =>
    exact AdvancedPostGame.resolution h hp ho hdata hd.toResolve hd.lands_outside hnone heffect hl
  | early_pending first second i hn hf heffect hout hr hnext =>
    have hs := AdvancedEarly.after_early_general h hd hdata hbasis halive hf heffect hout hr
    exact AdvancedPendingInvariant.assembled h hp hs.data hs.outcome hnext hs.clock
      hs.entries hs.attackers hs.blockers hs.alive
  | early_normal first second last hn hf heffect hout hr hnext heLast =>
    have hs := AdvancedEarly.after_early_general h hd hdata hbasis halive hf heffect hout hr
    exact AdvancedPostGame.resolution h hp ho hs.data hs.domain hs.outside hs.outcome heLast hl

end AdvancedTransitionInvariant
