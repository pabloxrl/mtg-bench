import ActivatedWindowFrames
import InteractionBoundaries

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedSimpleWindows
open ActivatedWindowFrames

@[step] theorem main (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedGameDomain.Domain decks g) (live : g.outcome = none)
    (phase : g.phase = .Main1 ∨ g.phase = .Main2) (point : g.priority_point = none)
    (member : Action.Pass ∈ SpellLegalMenu.menu g)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedGameDomain.Domain decks r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := Or.inr phase
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.core.structural.inventory domain.core.structural.identities domain.core.structural.legacy domain.core.structural.triggers_empty live priority)
  apply InteractionPass.advances g actions (ActivatedGameDomain.Domain decks) live actual
    (by simpa only [order] using member) (domain.core.structural.protocol.owner priority) passed
    (by simp [alloc.vec.Vec.length,empty]) ?_ (fun _ valid => valid.core.structural.triggers_empty)
  intro pool zero
  change Game.advance_priority_window (cleared g pool) ⦃ r => ActivatedGameDomain.Domain decks r ⦄
  rcases phase with phase | phase
  · rw [InteractionBoundaries.main_one (cleared g pool) point phase,WP.spec_ok]
    apply reset decks g _ domain empty
    · rfl
    · rfl
    · rfl
    · rfl
    · exact ⟨rfl,fun _ => rfl⟩
    · exact ⟨domain.geometry.combat,domain.geometry.blockers⟩
    · exact cleared_pools g pool zero
  · rw [InteractionBoundaries.main_two (cleared g pool) point phase,WP.spec_ok]
    apply reset decks g _ domain empty
    · rfl
    · rfl
    · rfl
    · rfl
    · exact ⟨rfl,fun _ => rfl⟩
    · exact ⟨domain.geometry.combat,domain.geometry.blockers⟩
    · exact cleared_pools g pool zero

@[step] theorem attackers (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedGameDomain.Domain decks g) (live : g.outcome = none)
    (point : g.priority_point = some .AfterAttackers)
    (member : Action.Pass ∈ SpellLegalMenu.menu g)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedGameDomain.Domain decks r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.core.structural.inventory domain.core.structural.identities domain.core.structural.legacy domain.core.structural.triggers_empty live priority)
  apply InteractionPass.advances g actions (ActivatedGameDomain.Domain decks) live actual
    (by simpa only [order] using member) (domain.core.structural.protocol.owner priority) passed
    (by simp [alloc.vec.Vec.length,empty]) ?_ (fun _ valid => valid.core.structural.triggers_empty)
  intro pool zero
  change Game.advance_priority_window (cleared g pool) ⦃ r => ActivatedGameDomain.Domain decks r ⦄
  by_cases combat : g.combat.length = 0
  · rw [InteractionBoundaries.no_attackers (cleared g pool) point combat,WP.spec_ok]
    apply reset decks g _ domain empty
    · rfl
    · rfl
    · rfl
    · rfl
    · exact ⟨rfl,fun _ => rfl⟩
    · exact ⟨domain.geometry.combat,domain.geometry.blockers⟩
    · exact cleared_pools g pool zero
  · rw [InteractionBoundaries.blockers (cleared g pool) point combat,WP.spec_ok]
    apply reset decks g _ domain empty
    · rfl
    · rfl
    · rfl
    · rfl
    · refine ⟨domain.core.structural.protocol.active,?_⟩
      intro hasPriority
      simp [InteractionInvariant.HasPriority] at hasPriority
    · exact ⟨domain.geometry.combat,domain.geometry.blockers⟩
    · exact cleared_pools g pool zero

#print axioms main
#print axioms attackers
end ActivatedSimpleWindows
