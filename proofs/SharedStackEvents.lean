import EventCapacity

open Aeneas Aeneas.Std mtg_engine
namespace SharedStackEvents
noncomputable section

def triggered (s : StackSpell) : Bool :=
  match (Mana.facts s.card).ability with
  | .Triggered _ => true
  | _ => false

theorem exact_count (stack : List StackSpell) :
    (stack.filter triggered).length = (stack.map EventCapacity.stack).sum := by
  induction stack with
  | nil => simp
  | cons s rest ih =>
    cases definition : (Mana.facts s.card).ability <;>
      simp [triggered,EventCapacity.stack,EventCapacity.card,definition,ih,Nat.add_comm]

/-- Captured trigger objects remain charged until popped, so repeated placement
cannot evade the event budget by moving entries out of the pending batch. -/
theorem queued (g : Game) (budget : EventCapacity.Budget g) :
    (g.stack.val.filter triggered).length + g.triggers.pending.length ≤ 80 := by
  rw [exact_count]
  unfold EventCapacity.Budget EventCapacity.remaining at budget
  omega

#print axioms queued
end
end SharedStackEvents
