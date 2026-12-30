import SharedSpendingCasting
import SharedSpendingMana
import SharedSpendingLand
import SharedSpendingActivation
import SharedSpendingWait
import SharedPassCore

open Aeneas Aeneas.Std mtg_engine
namespace SharedPriorityCore

/-- Initialized ordinary-decision resources, APNAP protocol and the correlated
life clock. Combat/window closure is still required for whole-game induction. -/
structure Core (decks : Player → cards.Deck) (g : Game) : Prop extends toSpending : SharedSpendingCore.Core decks g where
  protocol : SharedProtocol.Valid g
  clock : SharedExactClock.WindowValid g

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Core (fun p => OpeningRound.get decks (OpeningTransition.actorFin p)) g ⦄ := by
  apply WP.spec_mono (WP.spec_and (SharedSpendingCore.initialized seed decks)
    (WP.spec_and (SharedProtocol.initialized seed decks) (SharedExactClock.initialized seed decks)))
  exact fun _ h => ⟨h.1,h.2.1,h.2.2⟩

theorem retained (decks : Player → cards.Deck) (g r : Game) (before : Core decks g)
    (resources : SharedSpendingCore.Core decks r) (protocol : SharedProtocol.Valid r)
    (frame : SharedDeclarationFrame.Frame g r) : Core decks r :=
  ⟨resources,protocol,SharedLifeFrames.clock g r before.clock frame.life⟩

@[step] theorem paid (decks : Player → cards.Deck) (g : Game) (hand : Usize)
    (payment : interaction.ManaPool) (actions : alloc.vec.Vec Action) (before : Core decks g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.CastPaid hand payment ∈ actions.val) :
    Game.apply g g.actor (.CastPaid hand payment) ⦃ r => r.1 = .Ok () ∧ Core decks r.2 ⦄ := by
  apply WP.spec_mono (SharedSpendingCasting.paid decks g hand payment actions before.toSpending before.protocol priority live menu legal)
  exact fun r h => ⟨h.1,retained decks g r.2 before h.2.1 h.2.2.1 h.2.2.2⟩

@[step] theorem targeted (decks : Player → cards.Deck) (g : Game) (hand : Usize)
    (payment : interaction.ManaPool) (targets : Targets) (actions : alloc.vec.Vec Action) (before : Core decks g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.CastTargeted hand payment targets ∈ actions.val) :
    Game.apply g g.actor (.CastTargeted hand payment targets) ⦃ r => r.1 = .Ok () ∧ Core decks r.2 ⦄ := by
  apply WP.spec_mono (SharedSpendingCasting.targeted decks g hand payment targets actions before.toSpending before.protocol priority live menu legal)
  exact fun r h => ⟨h.1,retained decks g r.2 before h.2.1 h.2.2.1 h.2.2.2⟩

@[step] theorem land (decks : Player → cards.Deck) (g : Game) (hand : Usize)
    (actions : alloc.vec.Vec Action) (before : Core decks g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.PlayLand hand ∈ actions.val) :
    Game.apply g g.actor (.PlayLand hand) ⦃ r => r.1 = .Ok () ∧ Core decks r.2 ⦄ := by
  apply WP.spec_mono (SharedSpendingLand.plays decks g hand actions before.toSpending before.protocol priority live menu legal)
  exact fun r h => ⟨h.1,retained decks g r.2 before h.2.1 h.2.2.1 h.2.2.2⟩

@[step] theorem mana (decks : Player → cards.Deck) (g : Game) (id : U8)
    (actions : alloc.vec.Vec Action) (before : Core decks g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.ActivateMana id ∈ actions.val) :
    Game.apply g g.actor (.ActivateMana id) ⦃ r => r.1 = .Ok () ∧ Core decks r.2 ⦄ := by
  apply WP.spec_mono (SharedSpendingMana.activates decks g id actions before.toSpending before.protocol priority live menu legal)
  exact fun r h => ⟨h.1,retained decks g r.2 before h.2.1 h.2.2.1 h.2.2.2⟩

@[step] theorem activation (decks : Player → cards.Deck) (g : Game) (id : U8)
    (payment : interaction.ManaPool) (targets : Targets) (actions : alloc.vec.Vec Action) (before : Core decks g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.Activate id payment targets ∈ actions.val) :
    Game.apply g g.actor (.Activate id payment targets) ⦃ r => r.1 = .Ok () ∧ Core decks r.2 ⦄ := by
  apply WP.spec_mono (SharedSpendingActivation.announces decks g id payment targets actions before.toSpending before.protocol priority live menu legal)
  exact fun r h => ⟨h.1,retained decks g r.2 before h.2.1 h.2.2.1 h.2.2.2⟩

@[step] theorem waiting (decks : Player → cards.Deck) (g : Game)
    (actions : alloc.vec.Vec Action) (before : Core decks g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.Pass ∈ actions.val)
    (passed : g.priority.passed = false) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Core decks r.2 ⦄ := by
  have empty := TriggerMenu.ordinary_empty g actions .Pass live menu legal
    (by simp [TriggerMenu.PlacementChoice])
  have holder := before.protocol.ordinary (SharedProtocol.empty g.triggers empty) priority
  have checked := SharedSpendingWait.waiting decks g actions before.toSpending before.protocol priority live menu legal passed
  rw [InteractionPass.waiting g actions live menu legal holder passed,WP.spec_ok] at checked ⊢
  exact ⟨checked.1,checked.2.1,checked.2.2,before.clock⟩

/-- A second pass resolving the top object retains clock credit and resets
APNAP ownership at the actual action boundary. Combat shape remains explicit. -/
@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (actions : alloc.vec.Vec Action) (before : Core decks g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.Pass ∈ actions.val)
    (passed : g.priority.passed = true) (nonempty : 0 < g.stack.length)
    (combat : g.combat.length ≤ 240) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ SharedSpendingCore.Core decks r.2 ∧
      SharedExactClock.WindowValid r.2 ∧ (r.2.outcome = none → Core decks r.2) ⦄ := by
  have empty := TriggerMenu.ordinary_empty g actions .Pass live menu legal
    (by simp [TriggerMenu.PlacementChoice])
  have holder := before.protocol.ordinary (SharedProtocol.empty g.triggers empty) priority
  let Q : Game → Prop := fun r => SharedSpendingCore.Core decks r ∧ r.active = g.active ∧
    r.priority = {g.priority with holder := g.priority.active,passed := false} ∧ SharedExactClock.WindowValid r
  have resolver : ∀ rest spell, rest.val ++ [spell] = g.stack.val →
      Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Q r ⦄ := by
    intro rest spell top
    apply WP.spec_mono (WP.spec_and (SharedSpendingCore.resolves decks g rest spell top.symm before.toSpending combat blockers)
      (WP.spec_and (SharedResolutionFields.resolves decks g rest spell top.symm before.toObjects before.stable before.lands combat blockers)
        (SharedLifeResolution.clock decks g rest spell top.symm before.toState before.clock combat blockers)))
    exact fun _ h => ⟨h.1,h.2.1.1,h.2.1.2,h.2.2⟩
  apply WP.spec_mono (SharedPass.resolves g actions Q live menu legal holder passed nonempty resolver)
  rintro r ⟨ok,resolved,⟨core,active,record,clock⟩,state⟩
  rw [state]
  have preserved : SharedSpendingCore.Core decks (SharedPass.normalized resolved) :=
    ⟨SharedExactFrame.preserves decks resolved _ core.toExact rfl rfl rfl rfl,core.spending⟩
  refine ⟨ok,preserved,clock,?_⟩
  intro terminal
  have reset : resolved.priority = ⟨resolved.active,resolved.active,false⟩ := by
    rw [record,active,← before.protocol.active]
  exact ⟨preserved,SharedPass.protocol resolved reset terminal,clock⟩

#print axioms waiting
#print axioms resolves
#print axioms initialized
#print axioms paid
#print axioms targeted
#print axioms land
#print axioms mana
#print axioms activation
end SharedPriorityCore
