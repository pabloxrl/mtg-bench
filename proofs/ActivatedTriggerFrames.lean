import ActivatedBoundaryEffect

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedTriggerFrames

def shape (g : Game) := g.triggers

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

theorem combat (g r : Game) (effect : AdvancedResolve.Effect g r) : r.triggers = g.triggers := by
  obtain ⟨ledger,al,dl,m0,m1,s0,s1,_,_,_,_,_,_,_,state⟩ := effect
  rw [state]

theorem advance (g r : Game) (effect : InteractionCombatAdvance.Transition g r) : r.triggers = g.triggers := by
  cases effect with
  | pending => rfl
  | terminal resolved _ effect _ => exact combat g resolved effect
  | normal resolved pruned _ effect _ _ frame _
  | early resolved pruned _ effect _ _ frame _ =>
    change pruned.triggers = g.triggers
    rw [frame]
    exact combat g resolved effect

theorem boundary (g r : Game) (effect : ActivatedBoundaryEffect.Effect g r) : r.triggers = g.triggers := by
  cases point : g.priority_point with
  | none =>
    simp only [ActivatedBoundaryEffect.Effect,point] at effect
    split_ifs at effect <;> rw [effect] <;> rfl
  | some window =>
    cases window <;> simp only [ActivatedBoundaryEffect.Effect,point] at effect
    case Upkeep =>
      split_ifs at effect with first
      · rw [effect]
      · obtain ⟨drawn,draw,state⟩ := effect
        have frame : drawn.triggers = g.triggers := by
          rcases draw with ⟨_,rfl⟩ | ⟨library,hand,c,_,_,rfl⟩ <;> rfl
        rw [state]
        split_ifs <;> exact frame
    case AfterAttackers => split_ifs at effect <;> rw [effect] <;> rfl
    case AfterBlockers =>
      obtain ⟨started,early,state,step⟩ := effect
      rw [advance started r step,state]
      rfl
    case AfterFirstDamage => exact advance {g with priority_point := none} r effect
    case EndStep =>
      unfold InteractionCleanup.Effect at effect
      split at effect
      · rw [effect]
      · obtain ⟨s0,s1,ready,turn,_,_,_,_,state⟩ := effect
        rw [state]
    all_goals rw [effect] <;> rfl

#print axioms effect
#print axioms combat
#print axioms advance
#print axioms boundary
end ActivatedTriggerFrames
