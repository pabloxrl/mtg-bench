import InteractionSupportedBoards
import InteractionOpeningInventory
import InteractionPriorityMenu

open Aeneas Aeneas.Std mtg_engine
namespace InteractionComposition
open OpeningTransition OpeningActions InteractionActivation InteractionInventory

/-- Shared initialized structural conditions. Damage reserves, turn bounds and
    combat reachability remain additional obligations before whole-game closure. -/
structure Domain (decks : Player → cards.Deck) (g : Game) : Prop where
  conserved : Conserved decks g
  allocation : InteractionObjectBudget.Budget g
  identities : InteractionIdentity.Fresh g
  supported : InteractionSupportedBoards.Supported g
  protocol : InteractionInvariant.Protocol g
  resources : SpellResource.Budget g
  triggers_empty : g.triggers.pending.val = []
  legacy : LegacyRegistry.Decks decks

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (fun p => OpeningRound.get decks (actorFin p))) :
    Game.new seed decks ⦃ g => Domain (fun p => OpeningRound.get decks (actorFin p)) g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  intro g h
  exact ⟨InteractionOpeningInventory.conserved _ g h,
    InteractionObjectBudget.opening _ g h, InteractionIdentity.opening _ g h,
    InteractionSupportedBoards.opening _ g h, InteractionInvariant.opening _ g h, SpellResource.opening _ g h,h.triggers_empty,legacy⟩

/-- Actual land application preserves the same conditions initialized by new.
    Card support, hand bounds, allocation capacity and source selection are
    derived, not assumed anew for the transition. -/
@[step] theorem land (decks : Player → cards.Deck) (g : Game) (h : Domain decks g)
    (live : g.outcome = none) (phase : g.phase = .Main1 ∨ g.phase = .Main2)
    (point : g.priority_point = none) (actions : alloc.vec.Vec Action)
    (menu : Game.legal_actions g = .ok actions) (i : Usize) (hm : Action.PlayLand i ∈ actions.val) :
    Game.apply g g.actor (.PlayLand i) ⦃ r => r.1 = .Ok () ∧ Domain decks r.2 ⦄ := by
  obtain ⟨timing, unused, c, selected, card⟩ := SpellLandSelection.from_inventory decks g h.conserved h.identities h.legacy
    live phase point actions menu i hm
  have hi := (List.getElem?_eq_some_iff.mp selected).1
  have priority : InteractionInvariant.HasPriority g := Or.inr phase
  have holder := h.protocol.owner priority
  have cap := InteractionObjectBudget.capacity decks g h.conserved h.allocation
  have inventory := InteractionLand.preserves decks g h.conserved h.protocol priority i actions live menu hm hi (by omega)
  have allocation := InteractionObjectBudget.land decks g h.conserved h.allocation i actions live holder menu hm hi
  have identities := InteractionIdentity.land decks g h.identities h.conserved h.allocation i actions live holder menu hm hi
  have supported := InteractionSupportedBoards.land decks g h.supported h.conserved h.allocation h.identities h.legacy live phase point actions menu i hm
  have resources := SpellResourceAllocation.land decks g h.conserved h.allocation h.resources i actions live holder menu hm hi
  have total := seat_total decks g h.conserved g.actor
  rw [actor_seat] at total
  have triggers : Game.apply g g.actor (.PlayLand i) ⦃ r => r.2.triggers.pending.val = [] ⦄ := by
    apply WP.spec_mono (InteractionLand.plays g i actions live holder menu hm (by omega) hi (by omega) (by omega))
    rintro r ⟨_,hand,board,next,_,_,_,state⟩
    rw [state]
    exact h.triggers_empty
  apply WP.spec_mono (WP.spec_and triggers
    (WP.spec_and (WP.spec_and inventory (WP.spec_and allocation (WP.spec_and identities supported))) resources))
  rintro r ⟨empty,result⟩
  have hr := result.1
  exact ⟨hr.1.1, ⟨hr.1.2.1, hr.2.1.2, hr.2.2.1.2, hr.2.2.2.2, hr.1.2.2, result.2.2,empty,h.legacy⟩⟩

/-- The shared domain supplies the structural fields of the runtime damage
    domain. Reserving positive damage is intentionally a separate condition. -/
theorem ready (decks : Player → cards.Deck) (g : Game) (h : Domain decks g)
    (counters : SpellCounterBound.Bounded 320 g) :
    InteractionEffects.Ready g 0 := by
  apply InteractionSupportedBoards.ready decks g h.supported h.conserved h.allocation h.identities ?_ counters
  have small := SpellResource.bounded decks g h.conserved h.resources
  intro i p hp
  have bound := small i p hp
  simp only [SpellTemporaryBounds.Stats] at bound ⊢
  omega

@[step] theorem legal_menu (decks : Player → cards.Deck) (g : Game) (h : Domain decks g)
    (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g) :
    Game.legal_actions g ⦃ r => r.length ≤ 417423442 ∧ r.val = SpellLegalMenu.menu g ⦄ :=
  SpellLegalMenu.from_inventory decks g h.conserved h.identities h.legacy h.triggers_empty live priority

/-- The first priority pass changes only decision ownership and pass history.
    All initialized structural conditions survive without new premises. -/
@[step] theorem waiting (decks : Player → cards.Deck) (g : Game) (h : Domain decks g)
    (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (member : Action.Pass ∈ actions.val) (first : g.priority.passed = false) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Domain decks r.2 ⦄ := by
  rw [InteractionPass.waiting g actions live menu member (h.protocol.owner priority) first]
  rw [WP.spec_ok]
  refine ⟨rfl, ?_⟩
  exact ⟨h.conserved, h.allocation, ⟨h.identities.below, h.identities.unique⟩, h.supported,
    InteractionInvariant.waiting g h.protocol, ⟨h.resources.nonnegative,h.resources.power,h.resources.toughness⟩,h.triggers_empty,h.legacy⟩

end InteractionComposition
