import SharedGlobal
import SharedCastingControl
import SharedLandControl
import SharedManaControl
import SharedActivationControl

open Aeneas Aeneas.Std mtg_engine
namespace SharedGlobalAnnouncements
open SharedGlobal

@[step] theorem paid (decks : Fin 2 → cards.Deck) (g : Game) (hand : Usize) (payment : interaction.ManaPool)
    (before : Live decks g) (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions) (member : Action.CastPaid hand payment ∈ actions.val) :
    Game.apply g g.actor (Action.CastPaid hand payment) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (SharedSpendingCasting.paid (playerDecks decks) g hand payment actions before.state.toSpending before.state.protocol priority live menu member)
    (SharedCastingControl.paid (playerDecks decks) g hand payment actions before.state.toSpending before.state.protocol priority live menu member))
  rintro r ⟨result,ok,control⟩
  have core := SharedTurnCore.retained (playerDecks decks) g r.2 before.state live result.2.1 result.2.2.1 result.2.2.2
  exact ⟨ok,fun _ => announced decks g r.2 before core priority control result.2.2.2.life⟩

#print axioms paid
@[step] theorem targeted (decks : Fin 2 → cards.Deck) (g : Game) (hand : Usize) (payment : interaction.ManaPool) (targets : Targets)
    (before : Live decks g) (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions) (member : Action.CastTargeted hand payment targets ∈ actions.val) :
    Game.apply g g.actor (Action.CastTargeted hand payment targets) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (SharedSpendingCasting.targeted (playerDecks decks) g hand payment targets actions before.state.toSpending before.state.protocol priority live menu member)
    (SharedCastingControl.targeted (playerDecks decks) g hand payment targets actions before.state.toSpending before.state.protocol priority live menu member))
  rintro r ⟨result,ok,control⟩
  have core := SharedTurnCore.retained (playerDecks decks) g r.2 before.state live result.2.1 result.2.2.1 result.2.2.2
  exact ⟨ok,fun _ => announced decks g r.2 before core priority control result.2.2.2.life⟩

#print axioms targeted
@[step] theorem land (decks : Fin 2 → cards.Deck) (g : Game) (hand : Usize)
    (before : Live decks g) (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions) (member : Action.PlayLand hand ∈ actions.val) :
    Game.apply g g.actor (Action.PlayLand hand) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (SharedSpendingLand.plays (playerDecks decks) g hand actions before.state.toSpending before.state.protocol priority live menu member)
    (SharedLandControl.plays (playerDecks decks) g hand actions before.state.toSpending before.state.protocol priority live menu member))
  rintro r ⟨result,ok,control⟩
  have core := SharedTurnCore.retained (playerDecks decks) g r.2 before.state live result.2.1 result.2.2.1 result.2.2.2
  exact ⟨ok,fun _ => announced decks g r.2 before core priority control result.2.2.2.life⟩

#print axioms land
@[step] theorem mana (decks : Fin 2 → cards.Deck) (g : Game) (id : U8)
    (before : Live decks g) (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions) (member : Action.ActivateMana id ∈ actions.val) :
    Game.apply g g.actor (Action.ActivateMana id) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (SharedSpendingMana.activates (playerDecks decks) g id actions before.state.toSpending before.state.protocol priority live menu member)
    (SharedManaControl.activates (playerDecks decks) g id actions before.state.toSpending before.state.protocol priority live menu member))
  rintro r ⟨result,ok,control⟩
  have core := SharedTurnCore.retained (playerDecks decks) g r.2 before.state live result.2.1 result.2.2.1 result.2.2.2
  exact ⟨ok,fun _ => announced decks g r.2 before core priority control result.2.2.2.life⟩

#print axioms mana
@[step] theorem activation (decks : Fin 2 → cards.Deck) (g : Game) (id : U8) (payment : interaction.ManaPool) (targets : Targets)
    (before : Live decks g) (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions) (member : Action.Activate id payment targets ∈ actions.val) :
    Game.apply g g.actor (Action.Activate id payment targets) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (SharedSpendingActivation.announces (playerDecks decks) g id payment targets actions before.state.toSpending before.state.protocol priority live menu member)
    (SharedActivationControl.announces (playerDecks decks) g id payment targets actions before.state.toSpending before.state.protocol priority live menu member))
  rintro r ⟨result,ok,control⟩
  have core := SharedTurnCore.retained (playerDecks decks) g r.2 before.state live result.2.1 result.2.2.1 result.2.2.2
  exact ⟨ok,fun _ => announced decks g r.2 before core priority control result.2.2.2.life⟩

#print axioms activation
end SharedGlobalAnnouncements
