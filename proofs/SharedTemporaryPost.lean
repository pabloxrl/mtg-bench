import SharedTemporaryFrames
import SharedCleanup
import SharedOrdinaryPost

open Aeneas Aeneas.Std mtg_engine
namespace SharedTemporaryPost
open SpellResource SpellResourcePost

theorem destroy (g after : Game) (id : U8)
    (effect : SharedDestroy.Destroyed g id after) (positive : Nonnegative g) : Growth g after 0 := by
  obtain ⟨gr0,gr1,b0,b1,batch,h0,h1,pending,rfl⟩ := effect
  apply removed g _ positive
  · have s0 : (g.seats.val[0].board.val.filter (fun p => !(p.id == id))).Sublist g.seats.val[0].board.val := List.filter_sublist
    have s1 : (g.seats.val[1].board.val.filter (fun p => !(p.id == id))).Sublist g.seats.val[1].board.val := List.filter_sublist
    simpa [objects,SpellDestroy.update,SpellDestroy.seatAt,Array.set_val_eq,h0.2,h1.2,
      SpellDestroy.retained] using s0.append s1
  · simp [graveCredit,SpellDestroy.update,SpellDestroy.seatAt,Array.set_val_eq,h0.1,h1.1,credits]
    omega

theorem removal_objects (g after : Game) (dt : Array Bool 240#usize)
    (effect : TriggerDeathRemoval.Effect g after dt) : (objects after).Sublist (objects g) := by
  obtain ⟨batch,s0,s1,pending,h0,h1,rfl⟩ := effect
  have zero := AdvancedDeaths.survivors_sublist dt g.seats[0].board.val
  have one := AdvancedDeaths.survivors_sublist dt g.seats[1].board.val
  rw [← h0.2.2.2.2] at zero
  rw [← h1.2.2.2.2] at one
  simpa [objects,Array.set_val_eq] using zero.append one

theorem removal_credit (g after : Game) (dt : Array Bool 240#usize)
    (effect : TriggerDeathRemoval.Effect g after dt) : graveCredit g ≤ graveCredit after := by
  obtain ⟨batch,s0,s1,pending,h0,h1,rfl⟩ := effect
  simp [graveCredit,Array.set_val_eq,h0.2.2.2.1,h1.2.2.2.1,credits]
  omega

theorem cleanup_credit (g pruned : Game) (effect : SharedCleanup.Post g pruned) :
    graveCredit g ≤ graveCredit pruned := by
  obtain ⟨cleared,effect,frame,_⟩ := effect
  rw [frame]
  exact removal_credit g cleared (Array.repeat 240#usize false) effect

theorem cleanup (g pruned : Game) (effect : SharedCleanup.Post g pruned)
    (positive : Nonnegative g) : Growth g pruned 0 := by
  obtain ⟨cleared,effect,frame,_⟩ := effect
  have sub := removal_objects g cleared (Array.repeat 240#usize false) effect
  have credit := removal_credit g cleared (Array.repeat 240#usize false) effect
  rw [frame]
  exact removed g _ positive sub credit

theorem ordinary_credit (g pruned : Game) (spell : StackSpell)
    (effect : SharedOrdinaryPost.Post g spell pruned) :
    graveCredit g + credit spell.card ≤ graveCredit pruned := by
  obtain ⟨grave,added,post⟩ := effect
  have preserved := cleanup_credit _ pruned post
  cases controller : spell.controller <;>
    simp [graveCredit,SpellPost.seated,OpeningTransition.actorIndex,TwoDeck.atPlayer,
      TwoDeck.player,Array.set_val_eq,controller,credits,added] at preserved ⊢
  all_goals omega

theorem ordinary (g pruned : Game) (spell : StackSpell)
    (effect : SharedOrdinaryPost.Post g spell pruned) (positive : Nonnegative g) : Growth g pruned 0 := by
  have credit := ordinary_credit g pruned spell effect
  obtain ⟨grave,added,cleared,removedEffect,frame,combat⟩ := effect
  have sub := removal_objects {g with seats := SpellPost.seated g spell grave} cleared
    (Array.repeat 240#usize false) removedEffect
  apply removed g pruned positive
  · rw [frame]
    cases controller : spell.controller <;>
      simpa [objects,SpellPost.seated,OpeningTransition.actorIndex,TwoDeck.atPlayer,
        TwoDeck.player,Array.set_val_eq,controller] using sub
  · omega

#print axioms destroy
#print axioms cleanup
#print axioms ordinary
end SharedTemporaryPost
