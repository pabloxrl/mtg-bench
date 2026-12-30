import SharedProgressRank
import SharedPotentialFrames
import SharedEventProgram

open Aeneas Aeneas.Std mtg_engine
namespace SharedResolutionMeasure
open SharedProgressRank
noncomputable section

/-- During effect execution existing stack entries and mana do not change.
Death captures transfer credit from future events into cheaper pending work. -/
theorem effects (g r : Game)
    (tokens : TokenCapacity.remaining r = TokenCapacity.remaining g)
    (events : EventCapacity.remaining r = EventCapacity.remaining g)
    (pending : g.triggers.pending.length ≤ r.triggers.pending.length)
    (stack : r.stack = g.stack) (mana : r.mana = g.mana)
    (growth : SharedPotentialFrames.Change g r) :
    priority r + 12 * g.next_id.val ≤ priority g + 12 * r.next_id.val := by
  have eventChange : futureEvents r + r.triggers.pending.length = futureEvents g + g.triggers.pending.length := by
    simp only [EventCapacity.remaining,stack] at events
    simp only [futureEvents,stack]
    omega
  simp only [SharedPotentialFrames.Change,SharedPotential.potential,stack,mana] at growth
  simp only [priority,tokens,stack,mana]
  omega

theorem trans (g middle r : Game)
    (one : priority middle + 12 * g.next_id.val ≤ priority g + 12 * middle.next_id.val)
    (two : priority r + 12 * middle.next_id.val ≤ priority middle + 12 * r.next_id.val) :
    priority r + 12 * g.next_id.val ≤ priority g + 12 * r.next_id.val := by omega

theorem destroyed (g r : Game) (id : U8) (h : SharedDestroy.Destroyed g id r) :
    priority r ≤ priority g := by
  have tokens := SharedDestroyCredit.credits g r id h
  have events := SharedDestroyEventCredit.credits g r id h
  have conservation := (SharedConservation.destroy g r id h).1
  have grow := SharedPotentialGrowth.destroyed g r id h
  have stack : r.stack = g.stack := by rw [conservation]
  have mana : r.mana = g.mana := by rw [conservation]
  have growth := SharedPotentialFrames.derived g r grow.2 grow.1 stack mana
  have pending : g.triggers.pending.length ≤ r.triggers.pending.length := by
    obtain ⟨grave0,grave1,board0,board1,batch,h0,h1,captured,rfl⟩ := h
    simp [captured,alloc.vec.Vec.length]
  have bound := effects g r tokens.1 events pending stack mana growth
  rw [tokens.2] at bound
  omega

#print axioms effects
#print axioms trans
#print axioms destroyed
end
end SharedResolutionMeasure
