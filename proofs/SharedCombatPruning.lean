import SharedCombatObjectProgram

open Aeneas Aeneas.Std mtg_engine
namespace SharedCombatPruning
open AdvancedSurvivors

def Pruned (g r : Game) : Prop := r.active = g.active ∧
  r.combat.val.map TwoDeck.combat = entries r g.combat.val

theorem entries_frame (g r : Game) (cs : List Combat)
    (seats : r.seats = g.seats) (active : r.active = g.active) : entries r cs = entries g cs := by
  have lives (player : Player) (id : U8) : live r player id = live g player id := by
    simp [live,board,seats]
  have functions (player : Player) : live r player = live g player := funext (lives player)
  simp [entries,entry,Blockers,active,functions]

theorem cleanup (g r : Game) (effect : SharedCleanup.Post g r) : Pruned g r := by
  obtain ⟨cleared,removed,frame,shape⟩ := effect
  obtain ⟨batch,s0,s1,pending,h0,h1,state⟩ := removed
  refine ⟨by rw [frame,state],?_⟩
  rw [← entries_frame cleared r g.combat.val (by rw [frame]) (by rw [frame])] at shape
  exact shape

theorem ordinary_cleanup (g r : Game) (spell : StackSpell) (effect : SharedOrdinaryPost.Post g spell r) : Pruned g r := by
  obtain ⟨grave,added,post⟩ := effect
  have h := cleanup {g with seats := SpellPost.seated g spell grave} r post
  exact ⟨h.1,h.2⟩

theorem after_frame (g middle r : Game) (pruned : Pruned g middle)
    (seats : r.seats = middle.seats) (active : r.active = middle.active)
    (combat : r.combat = middle.combat) : Pruned g r := by
  refine ⟨active.trans pruned.1,?_⟩
  rw [combat,entries_frame middle r g.combat.val seats active]
  exact pruned.2

theorem before_frame (g middle r : Game) (pruned : Pruned middle r)
    (active : middle.active = g.active) (combat : middle.combat = g.combat) : Pruned g r :=
  ⟨pruned.1.trans active,by simpa only [combat] using pruned.2⟩

theorem finish (g : Game) (controller : Player) (failed : Bool) :
    let r := SpellProgram.finish g controller failed
    r.seats = g.seats ∧ r.active = g.active ∧ r.combat = g.combat := by
  simp only [SpellProgram.finish]
  split_ifs <;> exact ⟨rfl,rfl,rfl⟩

@[step] theorem ability (g : Game) (spell : StackSpell) (program : spells.Program)
    (source : U8) (payload : spell.ability = some (source,program))
    (domain : SharedAbilityPost.Composition g spell program) :
    spells.Game.resolve_program g spell program ⦃ r => Pruned g r ⦄ := by
  apply WP.spec_mono (SharedAbilityPost.resolves g spell program source payload domain)
  rintro r ⟨after,failed,pruned,effects,post,state⟩
  have frame := (SharedConservation.executed g after spell program _ _ failed effects).1
  have controlled := before_frame g after pruned (cleanup after pruned post) (by rw [frame]) (by rw [frame])
  rw [state]
  have fields := finish pruned spell.controller failed
  exact after_frame g pruned _ controlled fields.1 fields.2.1 fields.2.2

@[step] theorem ordinary (g : Game) (spell : StackSpell) (program : spells.Program)
    (payload : spell.ability = none) (domain : SharedOrdinaryPost.Composition g spell program) :
    spells.Game.resolve_program g spell program ⦃ r => Pruned g r ⦄ := by
  apply WP.spec_mono (SharedOrdinaryPost.resolves g spell program payload domain)
  rintro r ⟨after,failed,pruned,effects,post,state⟩
  have frame := (SharedConservation.executed g after spell program _ _ failed effects).1
  have controlled := before_frame g after pruned (ordinary_cleanup after pruned spell post) (by rw [frame]) (by rw [frame])
  rw [state]
  have fields := finish pruned spell.controller failed
  exact after_frame g pruned _ controlled fields.1 fields.2.1 fields.2.2

#print axioms ability
#print axioms ordinary
end SharedCombatPruning
