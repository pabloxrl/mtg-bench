import SharedDecisionReady
import SharedDiscardAPI
import SharedReadyExits

open Aeneas Aeneas.Std mtg_engine
namespace SharedCleanupReady
open SharedDecisionReady

theorem effect (g r : Game) (phase : g.phase = .Cleanup)
    (h : InteractionCleanup.Effect g r) : Ready r := by
  constructor
  · intro damage point
    unfold InteractionCleanup.Effect at h
    split at h
    · subst r
      simp [phase] at damage
    · obtain ⟨s0,s1,ready,turn,h0,h1,hr,ht,rfl⟩ := h
      simp at damage
  · exact SharedReadyExits.cleanupDecisionLarge g r h

#print axioms effect
end SharedCleanupReady
