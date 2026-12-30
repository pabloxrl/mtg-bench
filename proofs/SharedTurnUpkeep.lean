import SharedTurnCore
import SharedUpkeep
import SharedUpkeepDrawClock

open Aeneas Aeneas.Std mtg_engine
namespace SharedTurnUpkeep
open ActivatedWindowFrames

@[step] theorem types (decks : Player → cards.Deck) (g : Game)
    (actions : alloc.vec.Vec Action) (before : SharedTurnCore.Core decks g)
    (live : g.outcome = none) (point : g.priority_point = some .Upkeep)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.Pass ∈ actions.val)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ SharedBoardTypeFrames.Valid r.2 ⦄ := by
  have pending := TriggerMenu.ordinary_empty g actions .Pass live menu legal (by simp [TriggerMenu.PlacementChoice])
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  have holder := before.protocol.ordinary (SharedProtocol.empty g.triggers pending) priority
  apply InteractionPass.advances_actor_stable g actions SharedBoardTypeFrames.Valid live menu legal holder passed
    (by simp [alloc.vec.Vec.length,empty]) ?_ (fun _ _ h => h)
  intro pool zero
  let initial : Game := {cleared g pool with priority_point := none}
  change Game.advance_priority_window (cleared g pool) ⦃ r => SharedBoardTypeFrames.Valid r ⦄
  by_cases first : g.turn = 1#u16
  · simp only [Game.advance_priority_window,cleared,point,first,↓reduceIte,WP.spec_ok]
    exact before.typed
  · simp only [Game.advance_priority_window,cleared,point,first,↓reduceIte]
    change (do let drawn ← Game.draw_for_turn initial
               if drawn.outcome.isNone then Game.open_priority drawn .Draw else .ok drawn)
      ⦃ r => SharedBoardTypeFrames.Valid r ⦄
    have bounds := SharedInventory.total decks g before.inventory g.active
    simp only [SharedInventory.inventory,SpellDestroy.seatInventory,List.length_append] at bounds
    have hand : (InteractionDraw.activeSeat initial).hand.length ≤ 40 := by
      change (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).hand.val.length ≤ 40
      omega
    have library : (InteractionDraw.activeSeat initial).library.length ≤ 40 := by
      change (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).library.val.length ≤ 40
      omega
    step with TurnDraw.draws initial hand library as ⟨drawn,effect⟩
    have typed : SharedBoardTypeFrames.Valid drawn := by
      intro i p member
      have same := (SharedDraw.zones initial drawn effect).boards i
      rw [same] at member
      exact before.typed i p member
    split
    · simp only [Game.open_priority,InteractionPriority.new_refines,bind_ok,WP.spec_ok]
      exact typed
    · simpa only [WP.spec_ok] using typed

@[step] theorem passes (decks : Player → cards.Deck) (g : Game)
    (actions : alloc.vec.Vec Action) (before : SharedTurnCore.Core decks g)
    (live : g.outcome = none) (phase : g.phase = .Main1) (point : g.priority_point = some .Upkeep)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.Pass ∈ actions.val)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ SharedTurnCore.Core decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (SharedUpkeep.passes decks g actions before.toPriority live phase point menu legal passed empty)
    (WP.spec_and (types decks g actions before live point menu legal passed empty)
      (SharedUpkeepDrawClock.passes decks g before.toPriority actions menu before.drawClock live phase point legal passed empty)))
  exact fun r h => ⟨h.1.1,h.1.2,h.2.1.2,h.2.2.2⟩

#print axioms types
#print axioms passes
end SharedTurnUpkeep
