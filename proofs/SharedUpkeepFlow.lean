import SharedTurnUpkeep
import ActivatedFlowUpkeep

open Aeneas Aeneas.Std mtg_engine
namespace SharedUpkeepFlow
open ActivatedFlow ActivatedFlowWindows ActivatedWindowFrames InteractionDraw

@[step] theorem upkeep (decks : Player → cards.Deck) (g : Game)
    (core : SharedTurnCore.Core decks g) (valid : Valid g) (live : g.outcome = none)
    (phase : g.phase = .Main1) (point : g.priority_point = some .Upkeep)
    (actions : alloc.vec.Vec Action) (actual : Game.legal_actions g = .ok actions) (member : Action.Pass ∈ actions.val) (passed : g.priority.passed = true)
    (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Valid r.2 ∧ r.2.triggers.pending.val = [] ∧ r.2.phase = .Main1 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  have pending := TriggerMenu.ordinary_empty g actions .Pass live actual member (by simp [TriggerMenu.PlacementChoice])
  have holder := core.protocol.ordinary (SharedProtocol.empty g.triggers pending) priority
  apply WP.spec_mono (InteractionPass.advances g actions
    (fun r => Valid r ∧ r.triggers.pending.val = [] ∧ r.phase = .Main1) live actual
    member holder passed
    (by simp [alloc.vec.Vec.length,empty]) ?_ (fun _ result => result.2.1))
  · intro r result
    exact result
  · intro pool zero
    let before : Game := {cleared g pool with priority_point := none}
    have beforeFlow : Valid before := by
      apply priority_valid
      · simp [InteractionInvariant.HasPriority,before,cleared,phase]
      · trivial
      · exact valid.positive
      · exact valid.quiet
      · exact valid.snapshot
    change Game.advance_priority_window (cleared g pool) ⦃ r => Valid r ∧ r.triggers.pending.val = [] ∧ r.phase = .Main1 ⦄
    by_cases first : g.turn = 1#u16
    · simp only [Game.advance_priority_window,cleared,point,first,↓reduceIte,WP.spec_ok]
      exact ⟨by simpa only [before,cleared,phase,first] using beforeFlow,pending,True.intro⟩
    · simp only [Game.advance_priority_window,cleared,point,first,↓reduceIte]
      change (do
        let drawn ← Game.draw_for_turn before
        if drawn.outcome.isNone then Game.open_priority drawn .Draw else .ok drawn)
        ⦃ r => Valid r ∧ r.triggers.pending.val = [] ∧ r.phase = .Main1 ⦄
      have total := SharedInventory.total decks g core.inventory g.active
      simp only [SharedInventory.inventory,SpellDestroy.seatInventory,List.length_append] at total
      have hand : (activeSeat before).hand.length ≤ 40 := by
        change (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).hand.val.length ≤ 40
        omega
      have library : (activeSeat before).library.length ≤ 40 := by
        change (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).library.val.length ≤ 40
        omega
      step with TurnDraw.draws before hand library as ⟨drawn,effect⟩
      have result := ActivatedFlowUpkeep.drawn before drawn beforeFlow phase rfl effect
      have drawnPhase : drawn.phase = .Main1 := by
        rcases effect with ⟨_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ <;> rfl
      have triggerFrame : drawn.triggers = before.triggers := by
        rcases effect with ⟨_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ <;> rfl
      have pending : drawn.triggers.pending.val = [] := by
        rw [triggerFrame]
        exact pending
      split
      · simp only [Game.open_priority,InteractionPriority.new_refines,bind_ok,WP.spec_ok]
        refine ⟨?_,pending,drawnPhase⟩
        have checked := ActivatedFlowUpkeep.opened drawn result drawnPhase
        simpa only [Game.open_priority,InteractionPriority.new_refines,bind_ok,WP.spec_ok] using checked
      · simpa only [WP.spec_ok] using And.intro result (And.intro pending drawnPhase)


#print axioms upkeep
end SharedUpkeepFlow
