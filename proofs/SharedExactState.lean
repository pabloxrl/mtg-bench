import SharedExactResolver
import SharedResolveState

open Aeneas Aeneas.Std mtg_engine
namespace SharedExactState

/-- The state invariant retains the recipe correlation needed by the tighter
life clock. Full control/menu/history closure is still a separate obligation. -/
structure Core (decks : Player → cards.Deck) (g : Game) : Prop extends toState : SharedStateCore.Core decks g where
  exactBudget : SharedExactAllocation.Budget decks g

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Core (fun p => OpeningRound.get decks (OpeningTransition.actorFin p)) g ⦄ := by
  apply WP.spec_mono (WP.spec_and (SharedStateCore.initialized seed decks)
    (SharedExactAllocation.initialized seed decks))
  exact fun _ h => ⟨h.1,h.2⟩

@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (top : g.stack.val = rest.val ++ [spell]) (before : Core decks g)
    (combat : g.combat.length ≤ 240) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Core decks r ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (SharedResolveState.resolves decks g rest spell top before.toState combat blockers)
    (SharedExactResolver.resolves decks g rest spell top before.toObjects before.exactBudget
      before.stable before.lands combat blockers))
  exact fun _ h => ⟨h.1,h.2⟩

#print axioms initialized
#print axioms resolves
end SharedExactState
