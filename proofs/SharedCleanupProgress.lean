import SharedStageRank
import SharedCleanupControls

open Aeneas Aeneas.Std mtg_engine
namespace SharedCleanupProgress
open ActivatedWindowFrames SharedStageRank

/-- A boundary advances the ordered stage at the same turn, or starts exactly
one new turn. Live-state draw bounds discharge the latter rank arithmetic. -/
def Advances (g r : Game) : Prop :=
  (r.turn = g.turn ∧ stage r < stage g) ∨ r.turn.val = g.turn.val + 1

theorem end_effect (g r : Game) (pool : interaction.ManaPool)
    (point : g.priority_point = some .EndStep)
    (h : InteractionCleanup.Effect {cleared g pool with phase := .Cleanup,priority_point := none} r) :
    Advances g r := by
  unfold InteractionCleanup.Effect at h
  split at h
  · rw [h]; exact Or.inl ⟨rfl,by simp [stage,cleared,point]⟩
  · obtain ⟨s0,s1,ready,turn,h0,h1,hr,ht,state⟩ := h
    rw [state]
    exact Or.inr ht

@[step] theorem end_step (decks : Player → cards.Deck) (g : Game)
    (core : SharedTurnCore.Core decks g) (live : g.outcome = none)
    (point : g.priority_point = some .EndStep)
    (actions : alloc.vec.Vec Action) (actual : Game.legal_actions g = .ok actions) (member : Action.Pass ∈ actions.val)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Advances g r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  have pending := TriggerMenu.ordinary_empty g actions .Pass live actual member (by simp [TriggerMenu.PlacementChoice])
  have holder := core.protocol.ordinary (SharedProtocol.empty g.triggers pending) priority
  apply InteractionPass.advances_actor_stable g actions (Advances g) live actual member holder passed
    (by simp [alloc.vec.Vec.length,empty]) ?_ (fun _ _ h => h)
  intro pool zero
  let before := {cleared g pool with phase := .Cleanup,priority_point := none}
  have turn := ActivatedDrawClock.turn_bound g core.drawClock live
  have bounds := SharedObjectBounds.boards g core.resources.1 core.resources.2.1
  have boards : ∀ p, (InteractionCleanup.seatAt before p).board.length ≤ 240 := by
    intro p
    cases p
    · exact bounds 0
    · exact bounds 1
  change Game.advance_priority_window (cleared g pool) ⦃ r => Advances g r ⦄
  rw [InteractionBoundaries.end_step (cleared g pool) point]
  change Game.cleanup before ⦃ r => Advances g r ⦄
  apply WP.spec_mono (SharedCleanupExecution.cleanup before boards (by change g.turn.val < 65535; omega))
  exact fun r cleaned => end_effect g r pool point cleaned

#print axioms end_effect
#print axioms end_step
end SharedCleanupProgress
