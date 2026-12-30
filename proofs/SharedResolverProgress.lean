import SharedStackProgress
import SharedDamageProgress

open Aeneas Aeneas.Std mtg_engine
namespace SharedResolverProgress
open SharedProgressRank
noncomputable section

theorem program (g r : Game) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (p : spells.Program) (ordinary : Bool)
    (top : g.stack.val = rest.val ++ [spell])
    (credit : TokenCapacity.program p ≤ TokenCapacity.stack spell)
    (h : SharedResolverSpec.Program (InteractionStack.popped g rest) spell p ordinary r) :
    priority r + 10 ≤ priority g := by
  have pop := SharedStackProgress.popped g rest spell top
  obtain ⟨after,failed,pruned,effects,post,state⟩ := h
  obtain ⟨weighted,allocated⟩ := SharedProgramProgress.executed _ after spell p _ _ failed effects
  have clean : priority pruned ≤ priority after := by
    cases ordinary
    · exact (SharedPostProgress.cleanup after pruned post).1
    · exact (SharedPostProgress.ordinary after pruned spell post).1
  rw [state,(SharedPostProgress.finish pruned spell.controller failed).1]
  change priority after + 12 * g.next_id.val ≤
    priority (InteractionStack.popped g rest) + 12 * after.next_id.val at weighted
  change after.next_id.val ≤ g.next_id.val + TokenCapacity.program p at allocated
  omega

theorem effect (g r : Game) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (top : g.stack.val = rest.val ++ [spell])
    (h : SharedResolverSpec.Effect (InteractionStack.popped g rest) spell r) :
    priority r + 10 ≤ priority g := by
  cases payload : spell.ability with
  | some captured =>
    obtain ⟨id,p⟩ := captured
    exact program g r rest spell p false top
      (by simp [TokenCapacity.stack,payload]) (by simpa only [SharedResolverSpec.Effect,payload] using h)
  | none =>
    cases definition : (Mana.facts spell.card).ability
    case Spell p =>
      exact program g r rest spell p true top
        (by simp [TokenCapacity.stack,TokenCapacity.card,payload,definition])
        (by simpa only [SharedResolverSpec.Effect,payload,definition] using h)
    case Damage first second =>
      simp only [SharedResolverSpec.Effect,payload,definition] at h
      obtain ⟨after,pruned,effects,post,state⟩ := h
      have pop := SharedStackProgress.popped g rest spell top
      have damage := SharedDamageProgress.effects _ after spell.targets first second effects
      have clean := (SharedPostProgress.ordinary after pruned spell post).1
      rw [state,SharedPostProgress.legacy_finish]
      omega
    all_goals
      have bound := SharedStackProgress.creature g r rest spell top payload
        (by intro p; simp [definition]) (by simpa only [SharedResolverSpec.Effect,payload,definition] using h)
      omega

#print axioms program
#print axioms effect
end
end SharedResolverProgress
