import ActivatedUpkeep
import ActivatedTurnDomain

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedUpkeepClock
open ActivatedWindowFrames OpeningTransition InteractionDraw

theorem effect (g before r : Game) (clock : ActivatedDrawClock.Bounded g)
    (live : g.outcome = none) (point : g.priority_point = some .Upkeep)
    (turn : before.turn = g.turn) (seats : before.seats = g.seats)
    (draw : TurnDraw.Effect before r) : ActivatedDrawClock.Bounded r := by
  rcases draw with ⟨_,rfl⟩ | ⟨library,hand,c,lib,_,rfl⟩
  · intro terminal
    simp at terminal
  · apply ActivatedDrawClock.drawn g _ clock live
    · exact turn
    ·
      have hl := congrArg List.length lib
      simp only [List.length_append,List.length_cons,List.length_nil] at hl
      unfold ActivatedDrawClock.libraries
      cases active : before.active <;>
        simp [activeSeat,TwoDeck.atPlayer,TwoDeck.player,actorIndex,active,Array.set_val_eq,alloc.vec.Vec.length,seats] at hl ⊢
      all_goals omega
    · exact point

@[step] theorem passes (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedGameDomain.Domain decks g) (clock : ActivatedDrawClock.Bounded g)
    (live : g.outcome = none) (phase : g.phase = .Main1) (point : g.priority_point = some .Upkeep)
    (member : Action.Pass ∈ SpellLegalMenu.menu g)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedDrawClock.Bounded r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.core.structural.inventory domain.core.structural.identities domain.core.structural.legacy domain.core.structural.triggers_empty live priority)
  apply InteractionPass.advances_actor_stable g actions ActivatedDrawClock.Bounded live actual
    (by simpa only [order] using member) (domain.core.structural.protocol.owner priority) passed
    (by simp [alloc.vec.Vec.length,empty]) ?_ (fun _ _ valid => valid)
  intro pool zero
  let before : Game := {cleared g pool with priority_point := none}
  change Game.advance_priority_window (cleared g pool) ⦃ r => ActivatedDrawClock.Bounded r ⦄
  by_cases first : g.turn = 1#u16
  · simp only [Game.advance_priority_window,cleared,point,first,↓reduceIte,WP.spec_ok]
    intro _
    have one := ActivatedInventory.seat_total decks g domain.core.structural.inventory .One
    have two := ActivatedInventory.seat_total decks g domain.core.structural.inventory .Two
    simp [TwoDeck.atPlayer,TwoDeck.player] at one two
    simp only [ActivatedDrawClock.libraries,alloc.vec.Vec.length]
    norm_num
    omega
  · simp only [Game.advance_priority_window,cleared,point,first,↓reduceIte]
    change (do
      let drawn ← Game.draw_for_turn before
      if drawn.outcome.isNone then Game.open_priority drawn .Draw else .ok drawn)
      ⦃ r => ActivatedDrawClock.Bounded r ⦄
    have total := ActivatedInventory.seat_total decks g domain.core.structural.inventory g.active
    have hand : (activeSeat before).hand.length ≤ 40 := by
      change (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).hand.length ≤ 40
      omega
    have library : (activeSeat before).library.length ≤ 40 := by
      change (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).library.length ≤ 40
      omega
    step with TurnDraw.draws before hand library as ⟨drawn,drawnEffect⟩
    have bounded := effect g before drawn clock live point rfl rfl drawnEffect
    have drawnPoint : drawn.priority_point = none := by
      rcases drawnEffect with ⟨_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ <;> rfl
    split
    · simp only [Game.open_priority,InteractionPriority.new_refines,bind_ok,WP.spec_ok]
      simpa [ActivatedDrawClock.Bounded,ActivatedDrawClock.libraries,ActivatedDrawClock.allowance,drawnPoint] using bounded
    · simpa only [WP.spec_ok] using bounded

#print axioms effect
#print axioms passes
end ActivatedUpkeepClock
