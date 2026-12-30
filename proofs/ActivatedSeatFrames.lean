import ActivatedCleanup

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedSeatFrames

/-- Drawing moves a card between hand and library while retaining board,
    graveyard and every allocated identity. This frame is shared by upkeep
    consumers rather than tied to a particular deck constructor. -/
theorem preserves (decks : Player → cards.Deck) (g r : Game)
    (domain : ActivatedGameDomain.Domain decks g)
    (inventory : ActivatedInventory.Conserved decks r)
    (board : ∀ i : Fin 2, r.seats.val[i.val].board = g.seats.val[i.val].board)
    (grave : ∀ i : Fin 2, r.seats.val[i.val].graveyard = g.seats.val[i.val].graveyard)
    (remaining : SpellAllocation.Retained g r)
    (nextId : r.next_id = g.next_id) (stack : r.stack = g.stack)
    (mana : r.mana = g.mana) (combat : r.combat = g.combat)
    (triggers : r.triggers = g.triggers)
    (protocol : InteractionInvariant.Protocol r) : ActivatedGameDomain.Domain decks r := by
  have b0 := board 0
  have b1 := board 1
  have gr0 := grave 0
  have gr1 := grave 1
  change r.seats.val[0].board = g.seats.val[0].board at b0
  change r.seats.val[1].board = g.seats.val[1].board at b1
  change r.seats.val[0].graveyard = g.seats.val[0].graveyard at gr0
  change r.seats.val[1].graveyard = g.seats.val[1].graveyard at gr1
  have bb0 : r.seats[0].board = g.seats[0].board := b0
  have bb1 : r.seats[1].board = g.seats[1].board := b1
  have gg0 : r.seats[0].graveyard = g.seats[0].graveyard := gr0
  have gg1 : r.seats[1].graveyard = g.seats[1].graveyard := gr1
  have ids : InteractionIdentity.ids r = InteractionIdentity.ids g := by
    simp only [InteractionIdentity.ids,bb0,bb1]
  have credit : ActivatedPotentialResolution.Credits g r := by
    intro i
    simp only [board i]
    exact le_refl _
  refine ⟨⟨⟨inventory,?_,?_,?_,protocol,by rw [triggers]; exact domain.core.structural.triggers_empty,domain.core.structural.legacy⟩,?_,
    le_trans (ActivatedPotentialResolution.decreases g r remaining credit stack mana) domain.core.potential,?_,DeploymentPlain.boards_eq domain.core.plain board⟩,?_,?_⟩
  · exact ⟨by simpa only [ids,nextId] using domain.core.structural.identities.below,
      by simpa only [ids] using domain.core.structural.identities.unique⟩
  · simpa only [InteractionObjectBudget.Budget,InteractionObjectBudget.used,bb0,bb1,gg0,gg1,nextId] using domain.core.structural.allocation
  · rw [stack]; exact domain.core.structural.payload
  · intro i
    simpa only [board i] using domain.core.bounds i
  · apply SpellResourceAllocation.statistics_eq g r domain.core.resource
    · simp only [SpellResource.objects,b0,b1]
    · simp only [SpellResource.graveCredit,gr0,gr1]
  · rw [combat]; exact domain.geometry.combat
  · intro c hc
    rw [combat] at hc
    exact domain.geometry.blockers c hc

#print axioms preserves
end ActivatedSeatFrames
