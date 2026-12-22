import ActivatedCombatMembership

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedCombatPost
open ActivatedCombatMembership

theorem same (g r : Game) (valid : Valid g)
    (seats : r.seats = g.seats) (active : r.active = g.active) (combat : r.combat = g.combat) : Valid r := by
  rcases valid with ⟨a,ar,b,br,l,h⟩
  constructor
  · simpa only [combat] using a
  · simpa only [combat,Reference,AdvancedSurvivors.board,seats,active] using ar
  · simpa only [combat] using b
  · simpa only [combat,Reference,AdvancedSurvivors.board,seats,active] using br
  · simpa only [combat] using l
  · simpa only [combat] using h

theorem entries_frame (g r : Game) (cs : List Combat)
    (seats : r.seats = g.seats) (active : r.active = g.active) :
    AdvancedSurvivors.entries r cs = AdvancedSurvivors.entries g cs := by
  have living (p : Player) : AdvancedSurvivors.live r p = AdvancedSurvivors.live g p := by
    funext id
    simp only [AdvancedSurvivors.live,AdvancedSurvivors.board,seats]
  have entry : AdvancedSurvivors.entry r = AdvancedSurvivors.entry g := by
    funext c
    simp only [AdvancedSurvivors.entry,AdvancedSurvivors.Blockers,active,living]
  simp only [AdvancedSurvivors.entries,active,living,entry]

theorem ability (g after pruned : Game) (valid : Valid g) (fresh : InteractionIdentity.Fresh g)
    (retained : SpellObjects.Retained g after) (frame : SpellConservation.Frame g after)
    (post : ActivatedPost.Post after pruned) : Valid pruned := by
  have objects := ActivatedFrames.objects after pruned post
  obtain ⟨s0,s1,_,_,state,shape⟩ := post
  apply ActivatedCombatMembership.pruned g pruned valid fresh
    (fun i => (objects i).trans (retained i))
  · rw [state]
    change after.active = g.active
    rw [frame]
  · have transport := entries_frame (ActivatedPost.cleared after s0 s1) pruned after.combat.val
      (by rw [state]) (by rw [state])
    have combat : after.combat = g.combat := by rw [frame]
    rw [← combat,transport]
    exact shape

theorem ordinary (g after pruned : Game) (spell : StackSpell) (valid : Valid g)
    (fresh : InteractionIdentity.Fresh g) (retained : SpellObjects.Retained g after)
    (frame : SpellConservation.Frame g after) (post : SpellPost.Post after spell pruned) : Valid pruned := by
  have objects := SpellObjects.post after pruned spell post
  obtain ⟨grave,s0,s1,_,_,_,state,shape⟩ := post
  apply ActivatedCombatMembership.pruned g pruned valid fresh
    (fun i => (objects i).trans (retained i))
  · rw [state]
    change after.active = g.active
    rw [frame]
  · have transport := entries_frame (SpellPost.cleared after spell grave s0 s1) pruned after.combat.val
      (by rw [state]) (by rw [state])
    have combat : after.combat = g.combat := by rw [frame]
    rw [← combat,transport]
    exact shape

theorem finish (g : Game) (controller : Player) (failed : Bool) (valid : Valid g) :
    Valid (SpellProgram.finish g controller failed) := by
  simp only [SpellProgram.finish]
  split_ifs <;> exact same g _ valid rfl rfl rfl

#print axioms same
#print axioms ability
#print axioms ordinary
#print axioms finish
end ActivatedCombatPost
