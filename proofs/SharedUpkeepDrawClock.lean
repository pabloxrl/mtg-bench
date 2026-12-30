import SharedUpkeep
import ActivatedUpkeepClock

open Aeneas Aeneas.Std mtg_engine
namespace SharedUpkeepDrawClock
open ActivatedWindowFrames OpeningTransition InteractionDraw

@[step] theorem passes (decks : Player → cards.Deck) (g : Game)
    (domain : SharedPriorityCore.Core decks g)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions) (clock : ActivatedDrawClock.Bounded g)
    (live : g.outcome = none) (phase : g.phase = .Main1) (point : g.priority_point = some .Upkeep)
    (member : Action.Pass ∈ actions.val)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedDrawClock.Bounded r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  have batch := TriggerMenu.ordinary_empty g actions .Pass live menu member
    (by simp [TriggerMenu.PlacementChoice])
  have holder := domain.protocol.ordinary (SharedProtocol.empty g.triggers batch) priority
  apply InteractionPass.advances_actor_stable g actions ActivatedDrawClock.Bounded live menu member holder passed
    (by simp [alloc.vec.Vec.length,empty]) ?_ (fun _ _ valid => valid)
  intro pool zero
  let before : Game := {cleared g pool with priority_point := none}
  change Game.advance_priority_window (cleared g pool) ⦃ r => ActivatedDrawClock.Bounded r ⦄
  by_cases first : g.turn = 1#u16
  · simp only [Game.advance_priority_window,cleared,point,first,↓reduceIte,WP.spec_ok]
    intro _
    have one := SharedInventory.total decks g domain.inventory .One
    have two := SharedInventory.total decks g domain.inventory .Two
    simp [SharedInventory.inventory,SpellDestroy.seatInventory,TwoDeck.atPlayer,TwoDeck.player] at one two
    simp only [ActivatedDrawClock.libraries,alloc.vec.Vec.length]
    norm_num
    omega
  · simp only [Game.advance_priority_window,cleared,point,first,↓reduceIte]
    change (do
      let drawn ← Game.draw_for_turn before
      if drawn.outcome.isNone then Game.open_priority drawn .Draw else .ok drawn)
      ⦃ r => ActivatedDrawClock.Bounded r ⦄
    have total := SharedInventory.total decks g domain.inventory g.active
    simp only [SharedInventory.inventory,SpellDestroy.seatInventory,List.length_append] at total
    have hand : (activeSeat before).hand.length ≤ 40 := by
      change (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).hand.val.length ≤ 40
      omega
    have library : (activeSeat before).library.length ≤ 40 := by
      change (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).library.val.length ≤ 40
      omega
    step with TurnDraw.draws before hand library as ⟨drawn,drawnEffect⟩
    have bounded := ActivatedUpkeepClock.effect g before drawn clock live point rfl rfl drawnEffect
    have drawnPoint : drawn.priority_point = none := by
      rcases drawnEffect with ⟨_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ <;> rfl
    split
    · simp only [Game.open_priority,InteractionPriority.new_refines,bind_ok,WP.spec_ok]
      simpa [ActivatedDrawClock.Bounded,ActivatedDrawClock.libraries,ActivatedDrawClock.allowance,drawnPoint] using bounded
    · simpa only [WP.spec_ok] using bounded

#print axioms passes
end SharedUpkeepDrawClock
