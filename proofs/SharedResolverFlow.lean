import SharedCombatResolverShape
import SharedLifeResolution
import ActivatedFlow
import ActivatedAllocations

open Aeneas Aeneas.Std mtg_engine
namespace SharedResolverFlow

@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (top : g.stack.val = rest.val ++ [spell]) (before : SharedObjectCore.Core decks g)
    (stable : SharedStable.Stable g) (lands : SharedStable.LandsZero g)
    (combat : g.combat.length ≤ 240) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240)
    (flow : ActivatedFlow.Valid g) (zero : ActivatedAllocations.Zero g)
    (priority : InteractionInvariant.HasPriority g) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => ActivatedFlow.Valid r ∧ ActivatedAllocations.Zero r ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (SharedCombatResolverShape.resolves decks g rest spell top before stable lands combat blockers)
    (SharedLifeResolution.resolves decks g rest spell top before stable lands combat blockers))
  rintro r ⟨shape,life⟩
  have empty : g.combat.val = [] → r.combat.val = [] := by
    intro empty
    rcases shape with pruned | extended
    · have h := pruned.2
      simp [empty,AdvancedSurvivors.entries] at h
      exact h
    · rw [extended.2.1,empty]
  have fields := life.shape
  simp only [ActivatedLifeFrames.shape,Prod.mk.injEq] at fields
  refine ⟨ActivatedFlow.priority_frame g r flow priority fields.2.2.1 fields.2.1 fields.1
    empty fields.2.2.2.1 fields.2.2.2.2,?_⟩
  rcases shape with pruned | extended
  · exact ActivatedAllocations.pruned r r g.combat.val pruned.2
  · exact ActivatedAllocations.frame g r zero extended.2.1

#print axioms resolves
end SharedResolverFlow
