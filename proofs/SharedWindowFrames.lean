import SharedTurnCore
import SharedSimpleWindows
import SharedAttackersWindow

open Aeneas Aeneas.Std mtg_engine
namespace SharedWindowFrames
open ActivatedWindowFrames

def Supported (g : Game) : Prop :=
  (g.priority_point = none ∧ (g.phase = .Main1 ∨ g.phase = .Main2)) ∨
  g.priority_point = some .Draw ∨ g.priority_point = some .BeginningCombat ∨
  g.priority_point = some .AfterDamage ∨ g.priority_point = some .EndCombat ∨
  g.priority_point = some .AfterAttackers

@[step] theorem fields (g : Game) (actions : alloc.vec.Vec Action)
    (protocol : SharedProtocol.Valid g) (priority : InteractionInvariant.HasPriority g)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (member : Action.Pass ∈ actions.val) (passed : g.priority.passed = true)
    (empty : g.stack.val = []) (supported : Supported g) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ r.2.turn = g.turn ∧ r.2.seats = g.seats ⦄ := by
  have pending := TriggerMenu.ordinary_empty g actions .Pass live menu member (by simp [TriggerMenu.PlacementChoice])
  have holder := protocol.ordinary (SharedProtocol.empty g.triggers pending) priority
  apply InteractionPass.advances_actor_stable g actions (fun r => r.turn = g.turn ∧ r.seats = g.seats)
    live menu member holder passed (by simp [alloc.vec.Vec.length,empty]) ?_ (fun _ _ h => h)
  intro pool zero
  change Game.advance_priority_window (cleared g pool) ⦃ r => r.turn = g.turn ∧ r.seats = g.seats ⦄
  rcases supported with ⟨point,phase|phase⟩ | point | point | point | point | point
  · rw [InteractionBoundaries.main_one (cleared g pool) point phase,WP.spec_ok]
    exact ⟨rfl,rfl⟩
  · rw [InteractionBoundaries.main_two (cleared g pool) point phase,WP.spec_ok]
    exact ⟨rfl,rfl⟩
  · simp [Game.advance_priority_window,cleared,point]
  · simp [Game.advance_priority_window,cleared,point]
  · simp [Game.advance_priority_window,cleared,point,Game.open_priority,interaction.PriorityWindow.new]
  · simp [Game.advance_priority_window,cleared,point,Game.finish_combat]
  · by_cases combat : g.combat.length = 0
    · rw [InteractionBoundaries.no_attackers (cleared g pool) point combat,WP.spec_ok]
      exact ⟨rfl,rfl⟩
    · rw [InteractionBoundaries.blockers (cleared g pool) point combat,WP.spec_ok]
      exact ⟨rfl,rfl⟩

theorem retained (decks : Player → cards.Deck) (g r : Game) (before : SharedTurnCore.Core decks g)
    (live : g.outcome = none) (after : SharedPriorityCore.Core decks r)
    (turn : r.turn = g.turn) (seats : r.seats = g.seats) (supported : Supported g) :
    SharedTurnCore.Core decks r := by
  refine ⟨after,?_,?_⟩
  · simpa only [SharedBoardTypeFrames.Valid,seats] using before.typed
  · apply ActivatedDrawClock.window g r before.drawClock live turn
    · simp [ActivatedDrawClock.libraries,seats]
    · rcases supported with ⟨point,_⟩ | point | point | point | point | point <;> simp [point]

@[step] theorem main (decks : Player → cards.Deck) (g : Game) (actions : alloc.vec.Vec Action)
    (before : SharedTurnCore.Core decks g) (phase : g.phase = .Main1 ∨ g.phase = .Main2)
    (point : g.priority_point = none) (live : g.outcome = none)
    (menu : Game.legal_actions g = .ok actions) (member : Action.Pass ∈ actions.val)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ SharedTurnCore.Core decks r.2 ⦄ := by
  have supported : Supported g := Or.inl ⟨point,phase⟩
  apply WP.spec_mono (WP.spec_and
    (SharedPriorityWindows.main decks g actions before.toPriority phase point live menu member passed empty)
    (fields g actions before.protocol (Or.inr phase) live menu member passed empty supported))
  exact fun r h => ⟨h.1.1,retained decks g r.2 before live h.1.2 h.2.2.1 h.2.2.2 supported⟩

#print axioms fields
#print axioms main
end SharedWindowFrames
