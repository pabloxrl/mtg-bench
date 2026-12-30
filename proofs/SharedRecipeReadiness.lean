import SharedRecipeCore
import SharedReadiness
import SharedCharacteristicBounds

open Aeneas Aeneas.Std mtg_engine
namespace SharedRecipeReadiness

theorem modify (decks : Player → cards.Deck) (g : Game)
    (core : SharedRecipeCore.Core decks g) (spell : StackSpell)
    (slot : spells.TargetSlot) (change : spells.Modification)
    (amount : 0 ≤ change.power.val ∧ change.power.val ≤ 4 ∧
      0 ≤ change.toughness.val ∧ change.toughness.val ≤ 4) :
    SharedInstruction.Ready g spell (.Modify slot change) := by
  refine ⟨SharedObjectBounds.boards g core.resources.1 core.resources.2.1,?_⟩
  intro i p hp
  have temporary := SharedTemporaryBounds.bounded decks g core.inventory core.temporary i p hp
  unfold SpellTemporaryBounds.Stats at temporary
  unfold SpellModify.Safe
  omega

/-- Removal arithmetic follows from inventory, identity and resource bounds;
it does not assume that tokens consume physical cards. -/
theorem deaths (decks : Player → cards.Deck) (g : Game)
    (core : SharedRecipeCore.Core decks g) : TriggerDeathRemoval.Ready g := by
  refine ⟨SharedEventBounds.capture_room g core.events core.resources.1 core.resources.2.1,
    SharedObjectBounds.boards g core.resources.1 core.resources.2.1,?_,core.board,?_,?_⟩
  · intro i
    have zones := SharedZoneBounds.physical decks g core.inventory i
    omega
  · intro i p hp
    have member : p.id.val ∈ InteractionIdentity.ids g := by
      fin_cases i <;> simp only [InteractionIdentity.ids,List.mem_append]
      · exact Or.inl (List.mem_map.mpr ⟨p,hp,rfl⟩)
      · exact Or.inr (List.mem_map.mpr ⟨p,hp,rfl⟩)
    have below := core.resources.1.below p.id.val member
    have allocated := core.recipe.1
    omega
  · intro i p hp
    have temporary := SharedTemporaryBounds.bounded decks g core.inventory core.temporary i p hp
    have counters := SharedObjectBounds.counter_bound g core.resources.2.2 i p hp
    exact (SharedCharacteristicBounds.toughness p (core.board i p hp) counters
      ⟨temporary.2.2.1,by have upper := temporary.2.2.2; omega⟩).1

theorem cleanup (decks : Player → cards.Deck) (g : Game)
    (core : SharedRecipeCore.Core decks g) (combat : g.combat.length ≤ 240)
    (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) : SharedCleanup.Ready g := by
  refine ⟨deaths decks g core,?_,combat,blockers⟩
  intro i
  fin_cases i
  · exact InteractionIdentity.board_unique g core.resources.1 .One
  · exact InteractionIdentity.board_unique g core.resources.1 .Two

#print axioms modify
#print axioms deaths
#print axioms cleanup
end SharedRecipeReadiness
