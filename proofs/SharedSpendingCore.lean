import SharedExactState
import SharedExactFrame
import SharedPotentialResolution
import InteractionPass

open Aeneas Aeneas.Std mtg_engine
namespace SharedSpendingCore

/-- The state invariant carries the independently initialized spending bound.
Control/menu/combat closure remains separate from this resource contract. -/
structure Core (decks : Player → cards.Deck) (g : Game) : Prop extends toExact : SharedExactState.Core decks g where
  spending : SharedPotential.Budget g

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Core (fun p => OpeningRound.get decks (OpeningTransition.actorFin p)) g ⦄ := by
  apply WP.spec_mono (WP.spec_and (SharedExactState.initialized seed decks) (SharedPotential.initialized seed decks))
  exact fun _ h => ⟨h.1,h.2⟩

@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (top : g.stack.val = rest.val ++ [spell]) (before : Core decks g)
    (combat : g.combat.length ≤ 240) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Core decks r ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (SharedExactState.resolves decks g rest spell top before.toExact combat blockers)
    (SharedPotentialResolution.budget decks g rest spell top before.toState before.spending combat blockers))
  exact fun _ h => ⟨h.1,h.2⟩

@[step] theorem passes (decks : Player → cards.Deck) (g : Game)
    (actions : alloc.vec.Vec Action) (before : Core decks g)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.Pass ∈ actions.val) (holder : g.priority.holder = g.actor)
    (passed : g.priority.passed = true) (nonempty : 0 < g.stack.length)
    (combat : g.combat.length ≤ 240) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Core decks r.2 ⦄ := by
  apply InteractionPass.resolves_actor_stable g actions (Core decks) live menu legal holder passed nonempty
  · intro rest spell top
    exact resolves decks g rest spell top.symm before combat blockers
  · intro r player h
    exact ⟨SharedExactFrame.preserves decks r {r with actor := player} h.toExact rfl rfl rfl rfl,h.spending⟩

#print axioms initialized
#print axioms resolves
#print axioms passes
end SharedSpendingCore
