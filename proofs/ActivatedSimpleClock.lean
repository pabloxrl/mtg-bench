import ActivatedWindowClock
import InteractionBoundaries

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedSimpleClock
open ActivatedWindowFrames

@[step] theorem main (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedGameDomain.Domain decks g) (clock : ActivatedDrawClock.Bounded g) (live : g.outcome = none)
    (phase : g.phase = .Main1 ∨ g.phase = .Main2) (point : g.priority_point = none)
    (member : Action.Pass ∈ SpellLegalMenu.menu g)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedDrawClock.Bounded r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := Or.inr phase
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.core.structural.inventory domain.core.structural.identities domain.core.structural.legacy domain.core.structural.triggers_empty live priority)
  apply InteractionPass.advances_actor_stable g actions ActivatedDrawClock.Bounded live actual
    (by simpa only [order] using member) (domain.core.structural.protocol.owner priority) passed
    (by simp [alloc.vec.Vec.length,empty]) ?_ (fun _ _ valid => valid)
  intro pool zero
  change Game.advance_priority_window (cleared g pool) ⦃ r => ActivatedDrawClock.Bounded r ⦄
  rcases phase with phase | phase
  · rw [InteractionBoundaries.main_one (cleared g pool) point phase,WP.spec_ok]
    apply ActivatedDrawClock.window g _ clock live
    · rfl
    · exact le_refl _
    · simp [point]
  · rw [InteractionBoundaries.main_two (cleared g pool) point phase,WP.spec_ok]
    apply ActivatedDrawClock.window g _ clock live
    · rfl
    · exact le_refl _
    · simp [point]

@[step] theorem attackers (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedGameDomain.Domain decks g) (clock : ActivatedDrawClock.Bounded g) (live : g.outcome = none)
    (point : g.priority_point = some .AfterAttackers)
    (member : Action.Pass ∈ SpellLegalMenu.menu g)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedDrawClock.Bounded r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.core.structural.inventory domain.core.structural.identities domain.core.structural.legacy domain.core.structural.triggers_empty live priority)
  apply InteractionPass.advances_actor_stable g actions ActivatedDrawClock.Bounded live actual
    (by simpa only [order] using member) (domain.core.structural.protocol.owner priority) passed
    (by simp [alloc.vec.Vec.length,empty]) ?_ (fun _ _ valid => valid)
  intro pool zero
  change Game.advance_priority_window (cleared g pool) ⦃ r => ActivatedDrawClock.Bounded r ⦄
  by_cases combat : g.combat.length = 0
  · rw [InteractionBoundaries.no_attackers (cleared g pool) point combat,WP.spec_ok]
    apply ActivatedDrawClock.window g _ clock live
    · rfl
    · exact le_refl _
    · simp [point]
  · rw [InteractionBoundaries.blockers (cleared g pool) point combat,WP.spec_ok]
    apply ActivatedDrawClock.window g _ clock live
    · rfl
    · exact le_refl _
    · simp [point]

#print axioms main
#print axioms attackers
end ActivatedSimpleClock
