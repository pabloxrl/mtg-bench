import CombatPost
import AdvancedTransitionInvariant

open Aeneas Aeneas.Std mtg_engine
namespace CombatResolutionInvariant

/-- The invariant covers all sequencing outcomes, including a return for normal
    allocations after early-step deaths. All domains are derived from Inv. -/
theorem effect_valid {decks g r} (h : CombatInvariant.Inv decks g)
    (hp : g.phase = .Damage) (point : g.priority_point = none)
    (holder : g.priority.holder = g.active) (ho : g.outcome = none)
    (he : AdvancedAdvance.Transition g r) (hl : AdvancedClock.WindowValid r) :
    CombatInvariant.Inv decks r := by
  have hd := AdvancedGameDomain.domain h hp point
  apply AdvancedTransitionInvariant.preserved h (Or.inr hp) point holder ho hd
    (AdvancedCombatData.current h hp point) (fun _ => rfl) ho (AdvancedStart.alive h ho) ?_ ?_ ?_ he hl
  · intro c hc
    exact CombatState.entries h.valid c hc
  · rcases h.valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ha,_⟩
    exact ha
  · rcases h.valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hb,_⟩
    exact hb

@[step] theorem resolve_valid {decks g} (h : CombatInvariant.Inv decks g)
    (hp : g.phase = .Damage) (point : g.priority_point = none)
    (holder : g.priority.holder = g.active) (ho : g.outcome = none) :
    Game.advance_damage g ⦃ r => CombatInvariant.Inv decks r ⦄ := by
  apply WP.spec_mono (AdvancedAdvance.advance g (AdvancedGameDomain.domain h hp point))
  intro r hr
  exact effect_valid h hp point holder ho hr.1 hr.2

end CombatResolutionInvariant
