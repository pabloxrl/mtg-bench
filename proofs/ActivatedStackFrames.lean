import ActivatedBoundaryEffect

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedStackFrames

def shape (g : Game) := g.stack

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

theorem transition {g r} (step : InteractionCombatAdvance.Transition g r) : r.stack = g.stack := by
  cases step with
  | pending => rfl
  | terminal result hn effect over =>
    change result.stack = g.stack
    rw [AdvancedEffectFacts.frame effect]
  | normal result pruned hn effect live normal frame retained
  | early result pruned hn effect live first frame retained =>
    change pruned.stack = g.stack
    rw [frame,AdvancedEffectFacts.frame effect]
    rfl

theorem cleanup {g r} (effect : InteractionCleanup.Effect g r) : r.stack = g.stack := by
  unfold InteractionCleanup.Effect at effect
  split at effect
  · rw [effect]
  · obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := effect
    rfl

theorem boundary {g r} (effect : ActivatedBoundaryEffect.Effect g r) : r.stack = g.stack := by
  cases point : g.priority_point with
  | none =>
    simp only [ActivatedBoundaryEffect.Effect,point] at effect
    split at effect <;> rw [effect] <;> rfl
  | some p =>
    cases p <;> simp only [ActivatedBoundaryEffect.Effect,point] at effect
    case Upkeep =>
      split at effect
      · rw [effect]
      · obtain ⟨drawn,draw,rfl⟩ := effect
        have same : drawn.stack = g.stack := by
          rcases draw with ⟨_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ <;> rfl
        split <;> exact same
    case Draw | BeginningCombat | AfterDamage | EndCombat => rw [effect] <;> rfl
    case AfterAttackers => split at effect <;> rw [effect] <;> rfl
    case AfterBlockers =>
      obtain ⟨initial,_,frame,step⟩ := effect
      rw [transition step,frame]
      rfl
    case AfterFirstDamage => exact transition (g := {g with priority_point := none}) effect
    case EndStep => exact cleanup (g := {g with phase := .Cleanup,priority_point := none}) effect

#print axioms effect
#print axioms boundary
end ActivatedStackFrames
