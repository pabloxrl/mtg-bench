import InteractionDeclareState

namespace InteractionBlockBoundaryState
open TwoDeck

/-- Canonical blocker-declaration state used to establish the damage domain.
    No declaration is replayed: the existing combat record is retained. -/
theorem valid {decks s} (h : Valid decks s) (phase : s.phase = .block)
    (empty : s.stack = []) (live : s.outcome = none) :
    Valid decks (InteractionDeclareState.block s) := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩
  have settled := (h14 (by simp [phase]) (by simp [phase])).1
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,?_,h10,h11,?_,?_,?_,rfl,?_,h17,?_,?_,h20,h21,?_,?_,?_⟩
  · simp [InteractionDeclareState.block]
  · simp [InteractionDeclareState.block]
  · simp [InteractionDeclareState.block]
  · simp [InteractionDeclareState.block,settled]
  · simp [InteractionDeclareState.block,empty]
  · simp [InteractionDeclareState.block]
  · simp [InteractionDeclareState.block]
  · simpa only [InteractionDeclareState.block,phase] using h22
  · simp [InteractionDeclareState.block]
  · simpa only [InteractionDeclareState.block,live] using h24

theorem clock {s} (h : LifeClock s) (phase : s.phase = .block)
    (point : s.priorityPoint = some .afterBlockers) :
    LifeClock (InteractionDeclareState.block s) := by
  simpa [LifeClock,lifeCeiling,combatAllowance,InteractionDeclareState.block,phase,point] using h

end InteractionBlockBoundaryState
