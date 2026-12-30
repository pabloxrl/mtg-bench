import ActivatedFlowDamageEntry

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedFlowUpkeep
open ActivatedFlow ActivatedFlowWindows ActivatedWindowFrames InteractionDraw

theorem drawn (g r : Game) (valid : Valid g) (phase : g.phase = .Main1)
    (point : g.priority_point = none) (effect : TurnDraw.Effect g r) : Valid r := by
  have turn : r.turn = g.turn := by rcases effect with ⟨_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ <;> rfl
  have combat : r.combat = g.combat := by rcases effect with ⟨_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ <;> rfl
  have first : r.first_damage_step = g.first_damage_step := by rcases effect with ⟨_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ <;> rfl
  have early : r.early_participants = g.early_participants := by rcases effect with ⟨_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ <;> rfl
  have newPhase : r.phase = .Main1 := by rcases effect with ⟨_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ <;> rfl
  have newPoint : r.priority_point = none := by rcases effect with ⟨_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ <;> exact point
  apply priority_valid
  · simp [InteractionInvariant.HasPriority,newPhase]
  · simp [InteractionControl.Window,newPoint]
  · simpa only [turn] using valid.positive
  · intro _
    rw [combat]
    exact valid.quiet (Or.inr (Or.inr (Or.inl phase)))
  · simpa only [first,early] using valid.snapshot

@[step] theorem opened (g : Game) (valid : Valid g) (phase : g.phase = .Main1) :
    Game.open_priority g .Draw ⦃ r => Valid r ⦄ := by
  simp only [Game.open_priority,InteractionPriority.new_refines,bind_ok,WP.spec_ok]
  apply priority_valid
  · simp [InteractionInvariant.HasPriority]
  · simp [InteractionControl.Window,phase]
  · exact valid.positive
  · exact valid.quiet
  · exact valid.snapshot

@[step] theorem upkeep (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedInvariant.Domain decks g) (valid : Valid g) (live : g.outcome = none)
    (phase : g.phase = .Main1) (point : g.priority_point = some .Upkeep)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (passed : g.priority.passed = true)
    (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Valid r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.structural.inventory domain.structural.identities domain.structural.legacy domain.structural.triggers_empty live priority)
  apply WP.spec_mono (InteractionPass.advances g actions
    (fun r => Valid r ∧ r.triggers.pending.val = []) live actual
    (by simpa only [order] using member) (domain.structural.protocol.owner priority) passed
    (by simp [alloc.vec.Vec.length,empty]) ?_ (fun _ result => result.2))
  · intro r result
    exact ⟨result.1,result.2.1⟩
  · intro pool zero
    let before : Game := {cleared g pool with priority_point := none}
    have beforeFlow : Valid before := by
      apply priority_valid
      · simp [InteractionInvariant.HasPriority,before,cleared,phase]
      · trivial
      · exact valid.positive
      · exact valid.quiet
      · exact valid.snapshot
    change Game.advance_priority_window (cleared g pool) ⦃ r => Valid r ∧ r.triggers.pending.val = [] ⦄
    by_cases first : g.turn = 1#u16
    · simp only [Game.advance_priority_window,cleared,point,first,↓reduceIte,WP.spec_ok]
      exact ⟨by simpa only [before,cleared,phase,first] using beforeFlow,domain.structural.triggers_empty⟩
    · simp only [Game.advance_priority_window,cleared,point,first,↓reduceIte]
      change (do
        let drawn ← Game.draw_for_turn before
        if drawn.outcome.isNone then Game.open_priority drawn .Draw else .ok drawn)
        ⦃ r => Valid r ∧ r.triggers.pending.val = [] ⦄
      have total := ActivatedInventory.seat_total decks g domain.structural.inventory g.active
      have hand : (activeSeat before).hand.length ≤ 40 := by
        change (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).hand.length ≤ 40
        omega
      have library : (activeSeat before).library.length ≤ 40 := by
        change (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).library.length ≤ 40
        omega
      step with TurnDraw.draws before hand library as ⟨drawn,effect⟩
      have result := ActivatedFlowUpkeep.drawn before drawn beforeFlow phase rfl effect
      have drawnPhase : drawn.phase = .Main1 := by
        rcases effect with ⟨_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ <;> rfl
      have triggerFrame : drawn.triggers = before.triggers := by
        rcases effect with ⟨_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ <;> rfl
      have pending : drawn.triggers.pending.val = [] := by
        rw [triggerFrame]
        exact domain.structural.triggers_empty
      split
      · simp only [Game.open_priority,InteractionPriority.new_refines,bind_ok,WP.spec_ok]
        refine ⟨?_,pending⟩
        have checked := opened drawn result drawnPhase
        simpa only [Game.open_priority,InteractionPriority.new_refines,bind_ok,WP.spec_ok] using checked
      · simpa only [WP.spec_ok] using And.intro result pending

#print axioms drawn
#print axioms opened
#print axioms upkeep
end ActivatedFlowUpkeep
