import SharedCastProgress
import SharedGlobal
import SharedTriggerProgress

open Aeneas Aeneas.Std mtg_engine
namespace SharedPriorityProgress
open SharedGlobal (Live playerDecks)
open SharedProgressRank

@[step] theorem paid (decks : Fin 2 → cards.Deck) (g : Game) (index : Usize)
    (payment : interaction.ManaPool) (before : Live decks g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (member : Action.CastPaid index payment ∈ actions.val) :
    Game.apply g g.actor (.CastPaid index payment) ⦃ r => withPass r.2 < withPass g ⦄ := by
  have offered := SharedCastSelection.legal_spell (playerDecks decks) g before.state.toCore live priority actions menu
    (.CastPaid index payment) trivial member
  have selected := InteractionCastSelection.paid _ _ _ _ _ index payment offered
  apply WP.spec_mono (SharedCastSpec.paid (playerDecks decks) g index payment actions
    before.state.toSpending before.state.protocol priority live menu member)
  exact fun r effect => (SharedCastProgress.cast g r.2 index payment .None selected.1 effect).2

@[step] theorem targeted (decks : Fin 2 → cards.Deck) (g : Game) (index : Usize)
    (payment : interaction.ManaPool) (targets : Targets) (before : Live decks g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (member : Action.CastTargeted index payment targets ∈ actions.val) :
    Game.apply g g.actor (.CastTargeted index payment targets) ⦃ r => withPass r.2 < withPass g ⦄ := by
  have offered := SharedCastSelection.legal_spell (playerDecks decks) g before.state.toCore live priority actions menu
    (.CastTargeted index payment targets) trivial member
  have selected := InteractionCastSelection.targeted _ _ _ _ _ index payment targets offered
  apply WP.spec_mono (SharedCastSpec.targeted (playerDecks decks) g index payment targets actions
    before.state.toSpending before.state.protocol priority live menu member)
  exact fun r effect => (SharedCastProgress.cast g r.2 index payment targets selected.1 effect).2

@[step] theorem waiting (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (member : Action.Pass ∈ actions.val) (passed : g.priority.passed = false) :
    Game.apply g g.actor .Pass ⦃ r => withPass r.2 < withPass g ⦄ := by
  have pending := TriggerMenu.ordinary_empty g actions .Pass live menu member (by simp [TriggerMenu.PlacementChoice])
  have holder := before.state.protocol.ordinary (SharedProtocol.empty g.triggers pending) priority
  rw [InteractionPass.waiting g actions live menu member holder passed,WP.spec_ok]
  simp [withPass,SharedProgressRank.priority,TokenCapacity.remaining,futureEvents,passed]

#print axioms paid
#print axioms targeted
#print axioms waiting
end SharedPriorityProgress
