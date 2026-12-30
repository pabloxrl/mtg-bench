import SharedProgramProgress

open Aeneas Aeneas.Std mtg_engine
namespace SharedPostProgress
open SharedProgressRank
noncomputable section

theorem cleanup (g r : Game) (h : SharedCleanup.Post g r) :
    priority r ≤ priority g ∧ r.next_id = g.next_id := by
  have growth := SharedPotentialFrames.cleanup g r h
  have events := SharedEventProgram.cleanup g r h
  obtain ⟨cleared,removed,frame,_⟩ := h
  have allocationCredits := TriggerDeathRemoval.credits g cleared (Array.repeat 240#usize false) removed
  have identity : r.next_id = g.next_id := by rw [frame]; exact allocationCredits.2
  have tokens : TokenCapacity.remaining r = TokenCapacity.remaining g := by rw [frame]; exact allocationCredits.1
  have pending : g.triggers.pending.length ≤ r.triggers.pending.length := by
    rw [frame]
    obtain ⟨batch,s0,s1,captured,h0,h1,rfl⟩ := removed
    simp [captured,alloc.vec.Vec.length]
  have stack : r.stack = g.stack := by
    rw [frame]
    obtain ⟨batch,s0,s1,captured,h0,h1,rfl⟩ := removed
    rfl
  have mana : r.mana = g.mana := by
    rw [frame]
    obtain ⟨batch,s0,s1,captured,h0,h1,rfl⟩ := removed
    rfl
  have bound := SharedResolutionMeasure.effects g r tokens events pending stack mana growth
  rw [identity] at bound
  exact ⟨by omega,identity⟩

theorem seated (g : Game) (spell : StackSpell) (grave : alloc.vec.Vec cards.Card) :
    priority {g with seats := SpellPost.seated g spell grave} = priority g := by
  cases controller : spell.controller <;>
    simp [priority,TokenCapacity.remaining,TokenCapacity.seat,futureEvents,EventCapacity.seat,
      SharedPotential.unspent,SpellPost.seated,OpeningTransition.actorIndex,
      TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,controller]

theorem ordinary (g r : Game) (spell : StackSpell) (h : SharedOrdinaryPost.Post g spell r) :
    priority r ≤ priority g ∧ r.next_id = g.next_id := by
  obtain ⟨grave,added,post⟩ := h
  have result := cleanup _ r post
  rw [seated g spell grave] at result
  exact result

theorem finish (g : Game) (controller : Player) (failed : Bool) :
    priority (SpellProgram.finish g controller failed) = priority g ∧
      (SpellProgram.finish g controller failed).next_id = g.next_id := by
  simp only [SpellProgram.finish]
  split_ifs <;> exact ⟨rfl,rfl⟩

theorem legacy_finish (g : Game) :
    priority (InteractionDamageResolution.finish g) = priority g := by
  simp only [InteractionDamageResolution.finish]
  split_ifs <;> rfl

#print axioms cleanup
#print axioms seated
#print axioms ordinary
#print axioms finish
#print axioms legacy_finish
end
end SharedPostProgress
