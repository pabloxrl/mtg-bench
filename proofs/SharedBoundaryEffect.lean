import SharedGlobal
import ActivatedBoundaryEffect
import SharedCleanupExecution

open Aeneas Aeneas.Std mtg_engine
namespace SharedBoundaryEffect
open SharedGlobal ActivatedWindowFrames ActivatedBoundaryEffect

@[step] theorem advances (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (empty : g.stack.val = []) (notBlockers : g.priority_point ≠ some .AfterBlockers)
    (notFirst : g.priority_point ≠ some .AfterFirstDamage) (pool : interaction.ManaPool)
    (zero : InteractionMana.amounts pool = List.replicate 6 0) :
    Game.advance_priority_window (cleared g pool) ⦃ r => Effect (cleared g pool) r ⦄ := by
  have core := h.state
  have compatible := h.flow.compatible.window
  cases point : g.priority_point with
  | none =>
    have phase : g.phase = .Main1 ∨ g.phase = .Main2 := by
      simpa [InteractionInvariant.HasPriority,point] using priority
    rcases phase with phase | phase
    · rw [InteractionBoundaries.main_one (cleared g pool) point phase,WP.spec_ok]
      simp [Effect,opened,cleared,point,phase]
    · rw [InteractionBoundaries.main_two (cleared g pool) point phase,WP.spec_ok]
      simp [Effect,opened,cleared,point,phase]
  | some window =>
    cases window <;> simp only [InteractionControl.Window,point] at compatible
    case Upkeep =>
      by_cases first : g.turn = 1#u16
      · rw [InteractionBoundaries.first_upkeep (cleared g pool) point first,WP.spec_ok]
        simp [Effect,cleared,point,first]
      · let before := {cleared g pool with priority_point := none}
        simp only [Game.advance_priority_window,cleared,point,first,↓reduceIte]
        change (do let drawn ← Game.draw_for_turn before
                   if drawn.outcome.isNone then Game.open_priority drawn .Draw else .ok drawn)
          ⦃ r => _ ⦄
        have total := SharedInventory.total (playerDecks decks) g core.inventory g.active
        simp only [SharedInventory.inventory,SpellDestroy.seatInventory,List.length_append] at total
        have hand : (InteractionDraw.activeSeat before).hand.length ≤ 40 := by
          change (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).hand.val.length ≤ 40
          omega
        have library : (InteractionDraw.activeSeat before).library.length ≤ 40 := by
          change (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).library.val.length ≤ 40
          omega
        step with TurnDraw.draws before hand library as ⟨drawn,effect⟩
        simp only [Effect,cleared,point,first,↓reduceIte]
        split
        · rename_i alive
          simp only [Game.open_priority,InteractionPriority.new_refines,bind_ok,WP.spec_ok]
          exact ⟨drawn,effect,by simp [alive,opened]⟩
        · rename_i dead
          simp only [WP.spec_ok]
          exact ⟨drawn,effect,by simp [dead]⟩
    case Draw =>
      rw [InteractionBoundaries.draw (cleared g pool) point,WP.spec_ok]
      simp [Effect,cleared,point]
    case BeginningCombat =>
      rw [InteractionBoundaries.beginning_combat (cleared g pool) point,WP.spec_ok]
      simp [Effect,cleared,point]
    case AfterAttackers =>
      by_cases combat : g.combat.val = []
      · rw [InteractionBoundaries.no_attackers (cleared g pool) point (by simp [cleared,alloc.vec.Vec.length,combat]),WP.spec_ok]
        simp [Effect,cleared,point,combat,opened]
      · rw [InteractionBoundaries.blockers (cleared g pool) point (by simpa [cleared,alloc.vec.Vec.length] using combat),WP.spec_ok]
        simp [Effect,cleared,point,combat]
    case AfterBlockers => exact False.elim (notBlockers point)
    case AfterFirstDamage => exact False.elim (notFirst point)
    case AfterDamage =>
      rw [InteractionBoundaries.after_damage (cleared g pool) point,WP.spec_ok]
      simp [Effect,cleared,point,opened]
    case EndCombat =>
      rw [InteractionBoundaries.end_combat (cleared g pool) point]
      simp [Game.finish_combat,Effect,cleared,point]
    case EndStep =>
      rw [InteractionBoundaries.end_step (cleared g pool) point]
      have turn := ActivatedDrawClock.turn_bound g h.state.drawClock live
      apply WP.spec_mono (SharedCleanupExecution.cleanup {cleared g pool with phase := .Cleanup,priority_point := none}
        (by intro player; cases player
            · exact SharedObjectBounds.boards g core.resources.1 core.resources.2.1 0
            · exact SharedObjectBounds.boards g core.resources.1 core.resources.2.1 1)
        (by change g.turn.val < 65535; omega))
      intro r result
      simpa only [Effect,cleared,point] using result

#print axioms advances
end SharedBoundaryEffect
