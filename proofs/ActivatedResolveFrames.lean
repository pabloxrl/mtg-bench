import ActivatedResolveEffect

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedResolveFrames

def shape (g : Game) := (g.turn,g.phase,g.priority_point,g.mana,g.first_damage_step,g.early_participants)

theorem program_finish (g : Game) (controller : Player) (failed : Bool) :
    shape (SpellProgram.finish g controller failed) = shape g := by
  simp only [SpellProgram.finish]
  split_ifs <;> rfl

theorem damage_finish (g : Game) : shape (InteractionDamageResolution.finish g) = shape g := by
  simp only [InteractionDamageResolution.finish]
  split_ifs <;> rfl

theorem ability_post (g r : Game) (effect : ActivatedPost.Post g r) : shape r = shape g := by
  obtain ⟨s0,s1,_,_,frame,_⟩ := effect
  rw [frame]
  rfl

theorem effect (g r : Game) (spell : StackSpell) (effect : ActivatedResolveEffect.Effect g spell r) :
    shape r = shape g := by
  cases payload : spell.ability with
  | some captured =>
    obtain ⟨source,prog⟩ := captured
    simp only [ActivatedResolveEffect.Effect,payload] at effect
    obtain ⟨after,pruned,failed,execution,cleaned,rfl⟩ := effect
    have afterFrame := (SpellConservation.executed g after spell prog _ _ failed execution).1
    rw [program_finish,ability_post after pruned cleaned,afterFrame]
    rfl
  | none =>
    simp only [ActivatedResolveEffect.Effect,payload] at effect
    rcases effect with ⟨_,_,creature⟩ | ⟨first,second,after,pruned,_,execution,cleaned,rfl⟩ | ⟨prog,after,pruned,failed,_,execution,cleaned,rfl⟩
    · obtain ⟨board,next,_,_,rfl⟩ := creature
      rfl
    · have afterFrame := (InteractionEffects.effects_frame g after spell.targets first second execution).1
      obtain ⟨grave,s0,s1,_,_,_,frame,_⟩ := cleaned
      rw [damage_finish,frame,afterFrame]
      rfl
    · have afterFrame := (SpellConservation.executed g after spell prog _ _ failed execution).1
      have postFrame := (SpellPostFacts.post after pruned spell cleaned).frame
      rw [program_finish,postFrame,afterFrame]
      rfl

#print axioms effect
end ActivatedResolveFrames
