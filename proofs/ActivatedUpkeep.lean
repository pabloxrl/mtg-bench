import ActivatedDraw

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedUpkeep
open ActivatedWindowFrames

@[step] theorem opened (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedGameDomain.Domain decks g) (point : PriorityPoint) :
    Game.open_priority g point ⦃ r => ActivatedGameDomain.Domain decks r ⦄ := by
  simp only [Game.open_priority,InteractionPriority.new_refines,bind_ok,WP.spec_ok]
  exact ⟨⟨⟨domain.core.structural.inventory,
    ⟨domain.core.structural.identities.below,domain.core.structural.identities.unique⟩,
    domain.core.structural.allocation,domain.core.structural.payload,⟨rfl,fun _ => rfl⟩,domain.core.structural.triggers_empty,domain.core.structural.legacy⟩,
    domain.core.bounds,domain.core.potential,
    ⟨domain.core.resource.nonnegative,domain.core.resource.power,domain.core.resource.toughness⟩,domain.core.plain⟩,
    ⟨domain.geometry.combat,domain.geometry.blockers⟩⟩

@[step] theorem passes (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedGameDomain.Domain decks g) (live : g.outcome = none)
    (phase : g.phase = .Main1) (point : g.priority_point = some .Upkeep)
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
  let before : Game := {cleared g pool with priority_point := none}
  have beforeDomain : ActivatedGameDomain.Domain decks before := by
    apply reset decks g before domain empty (triggers := rfl)
    · rfl
    · rfl
    · rfl
    · exact ⟨domain.core.structural.protocol.active,fun _ => domain.core.structural.protocol.active⟩
    · exact ⟨domain.geometry.combat,domain.geometry.blockers⟩
    · exact cleared_pools g pool zero
  have holder : before.priority.holder = before.actor := domain.core.structural.protocol.active
  change Game.advance_priority_window (cleared g pool) ⦃ r => ActivatedGameDomain.Domain decks r ⦄
  by_cases first : g.turn = 1#u16
  · simp only [Game.advance_priority_window,cleared,point,first,↓reduceIte,WP.spec_ok]
    simpa only [before,cleared,phase,first] using beforeDomain
  · simp only [Game.advance_priority_window,cleared,point,first,↓reduceIte]
    change (do
      let drawn ← Game.draw_for_turn before
      if drawn.outcome.isNone then Game.open_priority drawn .Draw else .ok drawn)
      ⦃ r => ActivatedGameDomain.Domain decks r ⦄
    step with ActivatedDraw.draws decks before beforeDomain holder as ⟨drawn,drawnDomain⟩
    split
    · exact opened decks drawn drawnDomain .Draw
    · simpa only [WP.spec_ok] using drawnDomain

#print axioms opened
#print axioms passes
end ActivatedUpkeep
