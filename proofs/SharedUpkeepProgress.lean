import SharedStageRank
import SharedUpkeepFlow

open Aeneas Aeneas.Std mtg_engine
namespace SharedUpkeepProgress
open ActivatedWindowFrames InteractionDraw SharedStageRank

@[step] theorem upkeep (decks : Player → cards.Deck) (g : Game)
    (core : SharedTurnCore.Core decks g) (live : g.outcome = none)
    (phase : g.phase = .Main1) (point : g.priority_point = some .Upkeep)
    (actions : alloc.vec.Vec Action) (actual : Game.legal_actions g = .ok actions) (member : Action.Pass ∈ actions.val)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ r.2.turn = g.turn ∧ stage r.2 < stage g ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  have pending := TriggerMenu.ordinary_empty g actions .Pass live actual member (by simp [TriggerMenu.PlacementChoice])
  have holder := core.protocol.ordinary (SharedProtocol.empty g.triggers pending) priority
  apply InteractionPass.advances_actor_stable g actions (fun r => r.turn = g.turn ∧ stage r < stage g)
    live actual member holder passed (by simp [alloc.vec.Vec.length,empty]) ?_ (fun _ _ h => h)
  intro pool zero
  let before : Game := {cleared g pool with priority_point := none}
  change Game.advance_priority_window (cleared g pool) ⦃ r => r.turn = g.turn ∧ stage r < stage g ⦄
  by_cases first : g.turn = 1#u16
  · simp [Game.advance_priority_window,cleared,point,first,WP.spec_ok,stage,phase]
  · simp only [Game.advance_priority_window,cleared,point,first,↓reduceIte]
    change (do let drawn ← Game.draw_for_turn before
               if drawn.outcome.isNone then Game.open_priority drawn .Draw else .ok drawn)
      ⦃ r => r.turn = g.turn ∧ stage r < stage g ⦄
    have total := SharedInventory.total decks g core.inventory g.active
    simp only [SharedInventory.inventory,SpellDestroy.seatInventory,List.length_append] at total
    have hand : (activeSeat before).hand.length ≤ 40 := by
      change (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).hand.val.length ≤ 40
      omega
    have library : (activeSeat before).library.length ≤ 40 := by
      change (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).library.val.length ≤ 40
      omega
    step with TurnDraw.draws before hand library as ⟨drawn,effect⟩
    have turn : drawn.turn = g.turn := by
      rcases effect with ⟨_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ <;> rfl
    have drawnPhase : drawn.phase = .Main1 := by
      rcases effect with ⟨_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ <;> rfl
    have drawnPoint : drawn.priority_point = none := by
      rcases effect with ⟨_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ <;> rfl
    split
    · simp [Game.open_priority,InteractionPriority.new_refines,bind_ok,WP.spec_ok,stage,turn,point]
    · simp [WP.spec_ok,stage,turn,point,drawnPoint,drawnPhase]

#print axioms upkeep
end SharedUpkeepProgress
