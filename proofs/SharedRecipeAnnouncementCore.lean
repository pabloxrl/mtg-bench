import SharedRecipeCore
import SharedRecipeAnnouncement
import EventCreditAnnouncement

open Aeneas Aeneas.Std mtg_engine
namespace SharedRecipeAnnouncementCore

theorem frame (decks : Player → cards.Deck) (g r : Game)
    (before : SharedRecipeCore.Core decks g) (seats : r.seats = g.seats)
    (next : r.next_id = g.next_id)
    (physical : ∀ player, ActivatedInventory.stackCards r.stack.val player =
      ActivatedInventory.stackCards g.stack.val player)
    (recipe : SharedRecipeResources.Budget r) (events : EventCapacity.Budget r) :
    SharedRecipeCore.Core decks r := by
  have fresh : InteractionIdentity.Fresh r := by
    constructor
    · simpa only [InteractionIdentity.ids,seats,next] using before.resources.1.below
    · simpa only [InteractionIdentity.ids,seats] using before.resources.1.unique
  have inventory : SharedInventory.Conserved decks r := by
    intro player
    simpa only [SharedInventory.inventory,seats,physical] using before.inventory player
  have temporary : SpellResource.Budget r := by
    constructor
    · simpa only [SpellResource.objects,seats] using before.temporary.nonnegative
    · simpa only [SpellResource.power,SpellResource.objects,SpellResource.graveCredit,seats]
        using before.temporary.power
    · simpa only [SpellResource.toughness,SpellResource.objects,SpellResource.graveCredit,seats]
        using before.temporary.toughness
  refine ⟨⟨inventory,⟨fresh,?_,?_⟩,events,?_⟩,recipe,temporary⟩
  · unfold TokenCapacity.Budget
    have bound := recipe.1
    omega
  · unfold CounterCapacity.Budget
    have bound := recipe.2
    omega
  · intro i p member
    exact before.board i p (by simpa only [seats] using member)

@[step] theorem places (decks : Player → cards.Deck) (g : Game) (index : Usize)
    (targets : Targets) (actions : alloc.vec.Vec Action) (before : SharedRecipeCore.Core decks g)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.PlaceTrigger index targets ∈ actions.val)
    (owner : triggers.Batch.actor g.triggers = .ok (some g.actor))
    (inside : index.val < g.triggers.pending.length)
    (controller : g.triggers.pending.val[index.val].source.controller = g.actor)
    (capacity : g.stack.length < Usize.max) :
    Game.apply g g.actor (.PlaceTrigger index targets) ⦃ r =>
      r.1 = .Ok () ∧ SharedRecipeCore.Core decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (TriggerAnnounce.places g index targets actions live menu legal owner inside controller capacity)
    (WP.spec_and
      (SharedRecipeAnnouncement.places g index targets actions before.recipe live menu legal owner inside controller capacity)
      (EventCreditAnnouncement.places g index targets actions before.events live menu legal owner inside controller capacity)))
  rintro r ⟨⟨ok,batch,stack,active,pending,pushed,state⟩,recipe,events⟩
  refine ⟨ok,frame decks g r.2 before (by rw [state]) (by rw [state]) ?_ recipe.2 events.2⟩
  intro player
  rw [state]
  simp [pushed,ActivatedInventory.stackCards,TriggerAnnounce.object]

@[step] theorem removes (decks : Player → cards.Deck) (g : Game) (index : Usize)
    (actions : alloc.vec.Vec Action) (before : SharedRecipeCore.Core decks g)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.RemoveUnplaceableTrigger index ∈ actions.val)
    (owner : triggers.Batch.actor g.triggers = .ok (some g.actor))
    (inside : index.val < g.triggers.pending.length)
    (controller : g.triggers.pending.val[index.val].source.controller = g.actor) :
    Game.apply g g.actor (.RemoveUnplaceableTrigger index) ⦃ r =>
      r.1 = .Ok () ∧ SharedRecipeCore.Core decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (TriggerAnnounce.removes g index actions live menu legal owner inside controller)
    (WP.spec_and
      (SharedRecipeAnnouncement.removes g index actions before.recipe live menu legal owner inside controller)
      (EventCreditAnnouncement.removes g index actions before.events live menu legal owner inside controller)))
  rintro r ⟨⟨ok,batch,active,pending,state⟩,recipe,events⟩
  refine ⟨ok,frame decks g r.2 before (by rw [state]) (by rw [state]) ?_ recipe.2 events.2⟩
  intro player
  rw [state]

#print axioms places
#print axioms removes
end SharedRecipeAnnouncementCore
