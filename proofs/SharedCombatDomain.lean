import SharedCombatBlockers
import SharedCombatCharacteristics

open Aeneas Aeneas.Std mtg_engine
namespace SharedCombatDomain

theorem blockers (decks : Player → cards.Deck) (g : Game)
    (core : SharedRecipeCore.Core decks g) : SharedCombatBlockers.Domain g := by
  have boards := SharedObjectBounds.boards g core.resources.1 core.resources.2.1
  have bounds (i : Fin 2) (p : Permanent) (member : p ∈ g.seats.val[i.val].board.val) :=
    SharedCombatCharacteristics.power_bounds p (core.board i p member)
      (SharedCombatCharacteristics.counter g core.recipe i p member)
      (let temporary := SharedTemporaryBounds.bounded decks g core.inventory core.temporary i p member
       ⟨temporary.1,temporary.2.1⟩)
  have ids (i : Fin 2) (p : Permanent) (member : p ∈ g.seats.val[i.val].board.val) : p.id.val < 240 := by
    have present : p.id.val ∈ InteractionIdentity.ids g := by
      fin_cases i <;> simp only [InteractionIdentity.ids,List.mem_append]
      · exact Or.inl (List.mem_map.mpr ⟨p,member,rfl⟩)
      · exact Or.inr (List.mem_map.mpr ⟨p,member,rfl⟩)
    have below := core.resources.1.below p.id.val present
    have allocated := core.recipe.1
    omega
  constructor
  · intro player
    cases player
    · exact boards 0
    · exact boards 1
  · intro player
    exact InteractionIdentity.board_unique g core.resources.1 player
  · intro player p member
    cases player
    · exact core.board 0 p member
    · exact core.board 1 p member
  · intro player p member
    cases player
    · exact (bounds 0 p member).1
    · exact (bounds 1 p member).1
  · intro player p member
    cases player
    · exact (bounds 0 p member).2
    · exact (bounds 1 p member).2
  · intro player p member
    cases player
    · exact ids 0 p member
    · exact ids 1 p member

#print axioms blockers
end SharedCombatDomain
