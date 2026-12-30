import SharedPriorityCore
import SharedLibraryResolution
import SharedBoardTypeResolver

open Aeneas Aeneas.Std mtg_engine
namespace SharedTurnCore

/-- The expanded ordinary-decision invariant joins battlefield typing and the
mandatory-draw clock to physical resources, APNAP and correlated life credit. -/
structure Core (decks : Player → cards.Deck) (g : Game) : Prop extends toPriority : SharedPriorityCore.Core decks g where
  typed : SharedBoardTypeFrames.Valid g
  drawClock : ActivatedDrawClock.Bounded g

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Core (fun p => OpeningRound.get decks (OpeningTransition.actorFin p)) g ⦄ := by
  apply WP.spec_mono (WP.spec_and (SharedPriorityCore.initialized seed decks)
    (WP.spec_and (SharedBoardTypeFrames.initialized seed decks) (ActivatedDrawClock.initialized seed decks)))
  exact fun _ h => ⟨h.1,h.2.1,h.2.2⟩

theorem retained (decks : Player → cards.Deck) (g r : Game) (before : Core decks g)
    (live : g.outcome = none) (resources : SharedSpendingCore.Core decks r)
    (protocol : SharedProtocol.Valid r) (frame : SharedDeclarationFrame.Frame g r) : Core decks r :=
  ⟨SharedPriorityCore.retained decks g r before.toPriority resources protocol frame,
    frame.types before.typed,SharedDeclarationFrame.clock g r before.drawClock live frame⟩

@[step] theorem paid (decks : Player → cards.Deck) (g : Game) (hand : Usize)
    (payment : interaction.ManaPool) (actions : alloc.vec.Vec Action) (before : Core decks g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.CastPaid hand payment ∈ actions.val) :
    Game.apply g g.actor (.CastPaid hand payment) ⦃ r => r.1 = .Ok () ∧ Core decks r.2 ⦄ := by
  apply WP.spec_mono (SharedSpendingCasting.paid decks g hand payment actions before.toSpending before.protocol priority live menu legal)
  exact fun r h => ⟨h.1,retained decks g r.2 before live h.2.1 h.2.2.1 h.2.2.2⟩

@[step] theorem targeted (decks : Player → cards.Deck) (g : Game) (hand : Usize)
    (payment : interaction.ManaPool) (targets : Targets) (actions : alloc.vec.Vec Action) (before : Core decks g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.CastTargeted hand payment targets ∈ actions.val) :
    Game.apply g g.actor (.CastTargeted hand payment targets) ⦃ r => r.1 = .Ok () ∧ Core decks r.2 ⦄ := by
  apply WP.spec_mono (SharedSpendingCasting.targeted decks g hand payment targets actions before.toSpending before.protocol priority live menu legal)
  exact fun r h => ⟨h.1,retained decks g r.2 before live h.2.1 h.2.2.1 h.2.2.2⟩

@[step] theorem land (decks : Player → cards.Deck) (g : Game) (hand : Usize)
    (actions : alloc.vec.Vec Action) (before : Core decks g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.PlayLand hand ∈ actions.val) :
    Game.apply g g.actor (.PlayLand hand) ⦃ r => r.1 = .Ok () ∧ Core decks r.2 ⦄ := by
  apply WP.spec_mono (SharedSpendingLand.plays decks g hand actions before.toSpending before.protocol priority live menu legal)
  exact fun r h => ⟨h.1,retained decks g r.2 before live h.2.1 h.2.2.1 h.2.2.2⟩

@[step] theorem mana (decks : Player → cards.Deck) (g : Game) (id : U8)
    (actions : alloc.vec.Vec Action) (before : Core decks g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.ActivateMana id ∈ actions.val) :
    Game.apply g g.actor (.ActivateMana id) ⦃ r => r.1 = .Ok () ∧ Core decks r.2 ⦄ := by
  apply WP.spec_mono (SharedSpendingMana.activates decks g id actions before.toSpending before.protocol priority live menu legal)
  exact fun r h => ⟨h.1,retained decks g r.2 before live h.2.1 h.2.2.1 h.2.2.2⟩

@[step] theorem activation (decks : Player → cards.Deck) (g : Game) (id : U8)
    (payment : interaction.ManaPool) (targets : Targets) (actions : alloc.vec.Vec Action) (before : Core decks g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.Activate id payment targets ∈ actions.val) :
    Game.apply g g.actor (.Activate id payment targets) ⦃ r => r.1 = .Ok () ∧ Core decks r.2 ⦄ := by
  apply WP.spec_mono (SharedSpendingActivation.announces decks g id payment targets actions before.toSpending before.protocol priority live menu legal)
  exact fun r h => ⟨h.1,retained decks g r.2 before live h.2.1 h.2.2.1 h.2.2.2⟩

@[step] theorem waiting (decks : Player → cards.Deck) (g : Game)
    (actions : alloc.vec.Vec Action) (before : Core decks g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.Pass ∈ actions.val)
    (passed : g.priority.passed = false) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Core decks r.2 ⦄ := by
  have empty := TriggerMenu.ordinary_empty g actions .Pass live menu legal
    (by simp [TriggerMenu.PlacementChoice])
  have holder := before.protocol.ordinary (SharedProtocol.empty g.triggers empty) priority
  have checked := SharedPriorityCore.waiting decks g actions before.toPriority priority live menu legal passed
  rw [InteractionPass.waiting g actions live menu legal holder passed,WP.spec_ok] at checked ⊢
  exact ⟨checked.1,checked.2,before.typed,before.drawClock⟩

#print axioms initialized
#print axioms paid
#print axioms targeted
#print axioms land
#print axioms mana
#print axioms activation
#print axioms waiting
end SharedTurnCore
