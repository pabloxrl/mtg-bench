import SharedGlobal
import SharedActionNormalize

open Aeneas Aeneas.Std mtg_engine
namespace SharedDecisionReady

/-- Readiness of phases whose menu otherwise could contain only concession.
This is separate from termination: a decreasing rank alone cannot exclude a
stuck live state. -/
structure Ready (g : Game) : Prop where
  damage : g.phase = .Damage → g.priority_point = none → ∃ i, AdvancedPending.Next g (some i)
  cleanup : g.phase = .Cleanup → 7 < (InteractionCleanup.seatAt g g.active).hand.length

theorem priority (g : Game) (flow : ActivatedFlow.Valid g)
    (available : InteractionInvariant.HasPriority g) : Ready g := by
  constructor
  · intro phase point
    simp [InteractionInvariant.HasPriority,phase,point] at available
  · intro phase
    rcases available with window | main | main
    · cases point : g.priority_point with
      | none => simp [point] at window
      | some p =>
        have compatible := flow.compatible.window
        cases p <;> simp [InteractionControl.Window,point,phase] at compatible
    · simp [phase] at main
    · simp [phase] at main

theorem opening (decks : Fin 2 → cards.Deck) (g : Game)
    (h : OpeningInvariant.Inv decks g) : Ready g := by
  have stages := h.stage
  constructor
  · intro phase point
    simp [OpeningInvariant.Stage,phase] at stages
  · intro phase
    simp [OpeningInvariant.Stage,phase] at stages

#print axioms priority
#print axioms opening
end SharedDecisionReady
