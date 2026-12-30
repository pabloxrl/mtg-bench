import SharedResolverSpec
import SharedGlobal
import SharedPass

open Aeneas Aeneas.Std mtg_engine
namespace SharedPassSpec
open SharedGlobal

/-- The selected top object resolves once after two passes. New death/ETB
triggers change the next actor only after the complete resolution and SBAs. -/
def Resolved (g r : Game) : Prop :=
  ∃ (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (resolved : Game),
    g.stack.val = rest.val ++ [spell] ∧
    SharedResolverSpec.Effect (InteractionStack.popped g rest) spell resolved ∧
    r = SharedPass.normalized resolved

@[step] theorem resolves (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions) (member : Action.Pass ∈ actions.val)
    (passed : g.priority.passed = true) (nonempty : 0 < g.stack.length) :
    Game.apply g g.actor .Pass ⦃ r => Resolved g r.2 ⦄ := by
  have empty := TriggerMenu.ordinary_empty g actions .Pass live menu member (by simp [TriggerMenu.PlacementChoice])
  have holder := before.state.protocol.ordinary (SharedProtocol.empty g.triggers empty) priority
  have geometry := SharedGlobal.geometry decks g before
  apply WP.spec_mono (SharedPass.resolves g actions
    (fun r => ∃ (rest : alloc.vec.Vec StackSpell) (spell : StackSpell),
      g.stack.val = rest.val ++ [spell] ∧ SharedResolverSpec.Effect (InteractionStack.popped g rest) spell r)
    live menu member holder passed nonempty ?_)
  · rintro r ⟨ok,resolved,⟨rest,spell,top,effect⟩,state⟩
    exact ⟨rest,spell,resolved,top,effect,state⟩
  · intro rest spell top
    apply WP.spec_mono (SharedResolverSpec.resolves (playerDecks decks) g rest spell top.symm
      before.state.toObjects before.state.stable before.state.lands geometry.combat geometry.blockers)
    exact fun r effect => ⟨rest,spell,top.symm,effect⟩

#print axioms resolves
end SharedPassSpec
