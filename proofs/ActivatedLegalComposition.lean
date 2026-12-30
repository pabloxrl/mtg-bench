import ActivatedComposition
import ActivatedLegal

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedLegalComposition
open OpeningTransition OpeningActions InteractionActivation InteractionManaMenu

@[step] theorem announces (decks : Player → cards.Deck) (g : Game)
    (id : U8) (payment : interaction.ManaPool) (targets : Targets)
    (domain : ActivatedComposition.Domain decks g)
    (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (member : Action.Activate id payment targets ∈ SpellLegalMenu.menu g)
    (capacity : g.stack.length < Usize.max) :
    Game.apply g g.actor (.Activate id payment targets) ⦃ r =>
      r.1 = .Ok () ∧ ActivatedComposition.Domain decks r.2 ⦄ := by
  have holder := domain.protocol.owner priority
  have checked := SpellLegalMenu.from_physical_inventory decks g domain.inventory domain.identities domain.legacy domain.triggers_empty live priority
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _ checked
  have hm : Action.Activate id payment targets ∈ actions.val := by simpa only [order] using member
  have boardMember : Action.Activate id payment targets ∈ (seat g).board.val.flatMap
      (ActivatedOuter.sourceActions g (pool g) (InteractionTargetPool.targets g)) := by
    unfold SpellLegalMenu.menu at member
    split at member
    · exact ActivatedFullMenu.priority_source g id payment targets member
    · exact ActivatedFullMenu.main_source g id payment targets member
  obtain ⟨p,present,ability,definition,chosen⟩ := ActivatedMenuSafety.board_source g (pool g)
    (InteractionTargetPool.targets g) _ _ boardMember
  have registered : p.card.val < 52 := by
    apply ActivatedInventory.supported_legacy decks g domain.inventory domain.legacy g.actor
    simp [ActivatedInventory.inventory,InteractionInventory.seatCards,InteractionInventory.actor_seat]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p,present,rfl⟩)))
  have count := ActivatedInventory.seat_total decks g domain.inventory g.actor
  rw [InteractionInventory.actor_seat] at count
  have unique : ∀ a ∈ (seat g).board.val, ∀ b ∈ (seat g).board.val, a.id = b.id → a = b := by
    simpa only [InteractionInventory.actor_seat] using InteractionIdentity.board_unique g domain.identities g.actor
  have accessor : activated.Card.activation p.card = .ok (some ability) := by
    simp [activated.Card.activation,Mana.catalog_facts_refines p.card registered,definition]
  cases effect : ability.effect with
  | Mana kind amount =>
    obtain ⟨ident,_,eligible,payable,manaRoom⟩ := ActivatedMenuSafety.mana_menu g p ability (pool g)
      (InteractionTargetPool.targets g) kind amount id payment targets registered definition effect chosen
    subst id
    obtain ⟨paid,prepared⟩ := ActivatedAnnouncement.mana_preparation p ability kind amount (pool g) payment
      registered definition effect eligible payable manaRoom
    exact ActivatedComposition.announces decks g p payment targets ability (ActivatedSource.snapshot p)
      paid actions domain registered definition live holder actual hm (by omega) present unique
      accessor (ActivatedSource.refines p registered) prepared capacity
  | Program program =>
    obtain ⟨ident,eligible,payable,_⟩ := ActivatedMenuSafety.program_menu g p ability (pool g)
      (InteractionTargetPool.targets g) program id payment targets effect chosen
    subst id
    obtain ⟨paid,prepared⟩ := ActivatedAnnouncement.preparation p ability program (pool g) payment
      registered definition effect eligible payable
    exact ActivatedComposition.announces decks g p payment targets ability (ActivatedSource.snapshot p)
      paid actions domain registered definition live holder actual hm (by omega) present unique
      accessor (ActivatedSource.refines p registered) prepared capacity

/-- The first pass preserves the same initialized structural conditions while
    transferring decision ownership to the opponent. -/
@[step] theorem waiting (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedComposition.Domain decks g)
    (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (first : g.priority.passed = false) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedComposition.Domain decks r.2 ⦄ := by
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.inventory domain.identities domain.legacy domain.triggers_empty live priority)
  rw [InteractionPass.waiting g actions live actual (by simpa only [order] using member)
    (domain.protocol.owner priority) first,WP.spec_ok]
  exact ⟨rfl,domain.inventory,⟨domain.identities.below,domain.identities.unique⟩,
    domain.allocation,domain.payload,InteractionInvariant.waiting g domain.protocol,domain.triggers_empty,domain.legacy⟩

/-- Illegal choices reject atomically under the same generated menu boundary. -/
@[step] theorem rejected (decks : Player → cards.Deck) (g : Game) (action : Action)
    (domain : ActivatedComposition.Domain decks g)
    (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (illegal : action ∉ SpellLegalMenu.menu g) :
    Game.apply g g.actor action ⦃ r => r.1 = .Err (.IllegalAction action g.phase) ∧ r.2 = g ⦄ := by
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.inventory domain.identities domain.legacy domain.triggers_empty live priority)
  rw [InteractionCasting.rejected_unchanged g action actions live actual (by simpa only [order] using illegal),WP.spec_ok]
  exact ⟨rfl,rfl⟩

#print axioms waiting
#print axioms rejected
#print axioms announces
end ActivatedLegalComposition
