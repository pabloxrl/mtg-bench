import ActivatedTurnDomain
import ActivatedWindowFrames

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedWindowClock
open ActivatedWindowFrames

@[step] theorem passes (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedGameDomain.Domain decks g) (clock : ActivatedDrawClock.Bounded g)
    (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (member : Action.Pass ∈ SpellLegalMenu.menu g)
    (passed : g.priority.passed = true) (empty : g.stack.val = [])
    (window : g.priority_point = some .Draw ∨ g.priority_point = some .BeginningCombat ∨
      g.priority_point = some .AfterDamage ∨ g.priority_point = some .EndCombat) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedDrawClock.Bounded r.2 ⦄ := by
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.core.structural.inventory domain.core.structural.identities domain.core.structural.legacy domain.core.structural.triggers_empty live priority)
  apply InteractionPass.advances_actor_stable g actions ActivatedDrawClock.Bounded live actual
    (by simpa only [order] using member) (domain.core.structural.protocol.owner priority) passed
    (by simp [alloc.vec.Vec.length,empty]) ?_ (fun _ _ valid => valid)
  intro pool zero
  change Game.advance_priority_window (cleared g pool) ⦃ r => ActivatedDrawClock.Bounded r ⦄
  rcases window with point | point | point | point
  · simp only [Game.advance_priority_window,cleared,point,WP.spec_ok]
    apply ActivatedDrawClock.window g _ clock live
    · rfl
    · exact le_refl _
    · simp [point]
  · simp only [Game.advance_priority_window,cleared,point,WP.spec_ok]
    apply ActivatedDrawClock.window g _ clock live
    · rfl
    · exact le_refl _
    · simp [point]
  · simp only [Game.advance_priority_window,cleared,point,Game.open_priority,InteractionPriority.new_refines,bind_ok,WP.spec_ok]
    apply ActivatedDrawClock.window g _ clock live
    · rfl
    · exact le_refl _
    · simp [point]
  · simp only [Game.advance_priority_window,cleared,point,Game.finish_combat,WP.spec_ok]
    apply ActivatedDrawClock.window g _ clock live
    · rfl
    · exact le_refl _
    · simp [point]

#print axioms passes
end ActivatedWindowClock
