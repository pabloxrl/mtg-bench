import ActivatedGlobalAPI

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedCoreFrame

theorem preserves (decks : Player → cards.Deck) (g r : Game)
    (h : ActivatedInvariant.Domain decks g)
    (seats : r.seats = g.seats) (stack : r.stack = g.stack)
    (nextId : r.next_id = g.next_id) (mana : r.mana = g.mana)
    (triggers : r.triggers = g.triggers)
    (protocol : InteractionInvariant.Protocol r) : ActivatedInvariant.Domain decks r := by
  refine ⟨⟨?_,?_,?_,?_,protocol,by rw [triggers]; exact h.structural.triggers_empty,h.structural.legacy⟩,?_,?_,?_,
    DeploymentPlain.boards_eq h.plain (fun i => by rw [seats])⟩
  · simpa only [ActivatedInventory.Conserved,ActivatedInventory.inventory,seats,stack] using h.structural.inventory
  · have ids : InteractionIdentity.ids r = InteractionIdentity.ids g := by simp only [InteractionIdentity.ids,seats]
    exact ⟨by simpa only [ids,nextId] using h.structural.identities.below,
      by simpa only [ids] using h.structural.identities.unique⟩
  · simpa only [InteractionObjectBudget.Budget,InteractionObjectBudget.used,seats,nextId] using h.structural.allocation
  · simpa only [stack] using h.structural.payload
  · simpa only [ActivatedBoardFrames.Bounded,seats] using h.bounds
  · simpa only [ActivatedPotential.Budget,ActivatedPotential.potential,seats,stack,mana] using h.potential
  · refine ⟨?_,?_,?_⟩
    · simpa only [SpellResource.objects,seats] using h.resource.nonnegative
    · simpa only [SpellResource.objects,SpellResource.power,SpellResource.graveCredit,seats] using h.resource.power
    · simpa only [SpellResource.objects,SpellResource.toughness,SpellResource.graveCredit,seats] using h.resource.toughness

#print axioms preserves
end ActivatedCoreFrame
