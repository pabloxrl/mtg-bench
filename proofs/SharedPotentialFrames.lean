import SharedPotentialGrowth
import SharedOrdinaryPost

open Aeneas Aeneas.Std mtg_engine
namespace SharedPotentialFrames
open SharedPotential
open ActivatedPotential (credit)
noncomputable section

/-- The extra untapped-source allowance is charged only when the production
allocator advances. No iteration limit or truncation enters this relation. -/
def Change (g r : Game) : Prop := potential r + g.next_id.val ≤ potential g + r.next_id.val

theorem unchanged (g : Game) : Change g g := le_refl _

theorem trans (g middle r : Game) (one : Change g middle) (two : Change middle r) : Change g r := by
  unfold Change at *
  omega

theorem budget (g r : Game) (before : SharedPotential.Budget g) (change : Change g r) : SharedPotential.Budget r := by
  unfold Change SharedPotential.Budget at *
  omega

theorem derived (g r : Game) (remaining : SpellAllocation.Retained g r)
    (growth : SharedPotentialGrowth.Growth g r) (stack : r.stack = g.stack) (mana : r.mana = g.mana) : Change g r := by
  have one := remaining 0
  have two := remaining 1
  simp only [SpellAllocation.remaining] at one two
  change r.seats.val[0].hand.length + r.seats.val[0].library.length = g.seats.val[0].hand.length + g.seats.val[0].library.length at one
  change r.seats.val[1].hand.length + r.seats.val[1].library.length = g.seats.val[1].hand.length + g.seats.val[1].library.length at two
  unfold SharedPotentialGrowth.Growth SharedPotentialGrowth.boardTotal at growth
  simp only [Change,SharedPotential.potential,SharedPotential.unspent,stack,mana]
  omega

theorem executed (g r : Game) (spell : StackSpell) (p : spells.Program)
    (first second failed : Bool) (effect : SharedProgram.Executed g r spell p first second failed) : Change g r := by
  have growth := SharedPotentialGrowth.executed g r spell p first second failed effect
  have frame := (SharedConservation.executed g r spell p first second failed effect).1
  exact derived g r growth.2 growth.1 (by rw [frame]) (by rw [frame])

theorem cleanup (g r : Game) (effect : SharedCleanup.Post g r) : Change g r := by
  obtain ⟨cleared,removed,frame,_⟩ := effect
  obtain ⟨batch,s0,s1,pending,h0,h1,state⟩ := removed
  change TriggerDeathRemoval.SeatEffect g.seats.val[0] s0 (Array.repeat 240#usize false) at h0
  change TriggerDeathRemoval.SeatEffect g.seats.val[1] s1 (Array.repeat 240#usize false) at h1
  have sub0 := (AdvancedDeaths.survivors_sublist (Array.repeat 240#usize false) g.seats.val[0].board.val).map (fun p => credit p.tapped)
  have sub1 := (AdvancedDeaths.survivors_sublist (Array.repeat 240#usize false) g.seats.val[1].board.val).map (fun p => credit p.tapped)
  rw [← h0.2.2.2.2] at sub0
  rw [← h1.2.2.2.2] at sub1
  have zero := List.Sublist.sum_le_sum sub0 (fun a _ => Nat.zero_le a)
  have one := List.Sublist.sum_le_sum sub1 (fun a _ => Nat.zero_le a)
  rw [frame,state]
  simp [Change,SharedPotential.potential,SharedPotential.unspent,Array.set_val_eq,h0.2.1,h0.2.2.1,h1.2.1,h1.2.2.1]
  omega

theorem post (g r : Game) (spell : StackSpell) (effect : SharedOrdinaryPost.Post g spell r) : Change g r := by
  obtain ⟨grave,added,post⟩ := effect
  apply trans g {g with seats := SpellPost.seated g spell grave} r ?_ (cleanup _ _ post)
  cases player : spell.controller <;>
    simp [Change,SharedPotential.potential,SharedPotential.unspent,SpellPost.seated,
      OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,player]

theorem finish (g : Game) (controller : Player) (failed : Bool) :
    Change g (SpellProgram.finish g controller failed) := by
  simp only [SpellProgram.finish]
  split_ifs <;> exact unchanged g

theorem legacy_finish (g : Game) : Change g (InteractionDamageResolution.finish g) := by
  simp only [InteractionDamageResolution.finish]
  split_ifs <;> exact unchanged g

theorem popped (g : Game) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (top : g.stack.val = rest.val ++ [spell]) : Change g (InteractionStack.popped g rest) := by
  simp [Change,SharedPotential.potential,InteractionStack.popped,top]

#print axioms derived
#print axioms executed
#print axioms cleanup
#print axioms post
#print axioms popped
end
end SharedPotentialFrames
