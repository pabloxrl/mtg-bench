import SharedResolverProgress
import SharedPassSpec

open Aeneas Aeneas.Std mtg_engine
namespace SharedPassProgress
open SharedProgressRank SharedGlobal
noncomputable section

@[step] theorem resolves (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions) (member : Action.Pass ∈ actions.val)
    (passed : g.priority.passed = true) (nonempty : 0 < g.stack.length) :
    Game.apply g g.actor .Pass ⦃ r => withPass r.2 < withPass g ⦄ := by
  apply WP.spec_mono (SharedPassSpec.resolves decks g before priority live actions menu member passed nonempty)
  rintro r ⟨rest,spell,resolved,top,effect,state⟩
  have bound := SharedResolverProgress.effect g resolved rest spell top effect
  rw [state]
  have same : SharedProgressRank.priority (SharedPass.normalized resolved) = SharedProgressRank.priority resolved := rfl
  unfold withPass
  rw [same]
  split_ifs <;> omega

#print axioms resolves
end
end SharedPassProgress
