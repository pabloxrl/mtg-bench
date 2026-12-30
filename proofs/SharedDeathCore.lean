import SharedDefinedCore
import SharedRecipeReadiness

open Aeneas Aeneas.Std mtg_engine
namespace SharedDeathCore

/-- Simultaneous lethal removal preserves the shared resource and provenance
core while moving only physical cards to graveyards and capturing death events. -/
theorem preserves (decks : Player → cards.Deck) (g after : Game)
    (dt : Array Bool 240#usize) (before : SharedDefinedCore.Core decks g)
    (effect : TriggerDeathRemoval.Effect g after dt) : SharedDefinedCore.Core decks after := by
  have resources := SharedPostResources.removed g after dt effect before.resources
  have recipe := SharedRecipeResources.removal g after dt effect before.recipe
  have events : EventCapacity.Budget after := by
    simpa only [EventCapacity.Budget,EventCreditRemoval.credits g after dt effect] using before.events
  have pending := SharedTriggerRegistry.removal g after dt effect before.pending before.board
  have growth := SpellResourcePost.removed g after before.temporary.nonnegative
    (SharedTemporaryPost.removal_objects g after dt effect)
    (SharedTemporaryPost.removal_credit g after dt effect)
  have temporary : SpellResource.Budget after := by
    refine ⟨growth.nonnegative,?_,?_⟩
    · have old := before.temporary.power
      have power := growth.power
      have grave := growth.grave
      omega
    · have old := before.temporary.toughness
      have toughness := growth.toughness
      have grave := growth.grave
      omega
  obtain ⟨batch,s0,s1,captured,h0,h1,state⟩ := effect
  have inventory : SharedInventory.Conserved decks after := by
    intro player
    apply List.Perm.trans _ (before.inventory player)
    apply SharedInventory.seats_conserve g after (by rw [state])
    intro player
    rw [state]
    cases player
    · simpa [TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] using SharedInventory.removed _ _ _ h0
    · simpa [TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] using SharedInventory.removed _ _ _ h1
  have board : SharedBoardRegistry.Registered after := by
    rw [state]
    intro i p member
    fin_cases i
    · simp [Array.set_val_eq,h0.2.2.2.2,AdvancedDeaths.survivors] at member
      exact before.board 0 p member.1
    · simp [Array.set_val_eq,h1.2.2.2.2,AdvancedDeaths.survivors] at member
      exact before.board 1 p member.1
  exact ⟨⟨⟨inventory,resources,events,board⟩,recipe,temporary⟩,pending,by rw [state]; exact before.payloads⟩

@[step] theorem removes (decks : Player → cards.Deck) (g : Game)
    (dt : Array Bool 240#usize) (before : SharedDefinedCore.Core decks g) :
    triggers.Game.remove_lethal_with_triggers g dt ⦃ r => SharedDefinedCore.Core decks r ⦄ := by
  have ready := SharedRecipeReadiness.deaths decks g before.toRecipe
  apply WP.spec_mono (TriggerDeathRemoval.removes g dt ready.room ready.boards ready.graves
    ready.cards ready.identities ready.toughness)
  exact fun r effect => preserves decks g r dt before effect

#print axioms preserves
#print axioms removes
end SharedDeathCore
