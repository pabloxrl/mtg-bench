import SharedProtocol

open Aeneas Aeneas.Std mtg_engine
namespace SharedProtocolFrame

/-- An ordinary action may change objects and mana and clear pass history.
With no pending events, the unchanged control fields preserve decision ownership. -/
theorem acted (g r : Game) (protocol : SharedProtocol.Valid g)
    (empty : TriggerOrder.owner g.triggers = none)
    (batch : r.triggers = g.triggers) (active : r.active = g.active)
    (actor : r.actor = g.actor) (phase : r.phase = g.phase)
    (point : r.priority_point = g.priority_point)
    (priority : r.priority = {g.priority with passed := false}) : SharedProtocol.Valid r := by
  have absent : TriggerOrder.owner r.triggers = none := by rw [batch,empty]
  refine ⟨?_,fun impossible => False.elim (impossible absent),?_,?_⟩
  · rw [priority,active]; exact protocol.active
  · intro p present
    rw [absent] at present
    contradiction
  · intro _ available
    have before : InteractionInvariant.HasPriority g := by
      simpa only [InteractionInvariant.HasPriority,point,phase] using available
    simpa only [priority,actor] using protocol.ordinary empty before

#print axioms acted
end SharedProtocolFrame
