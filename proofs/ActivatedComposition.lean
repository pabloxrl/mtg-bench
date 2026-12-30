import ActivatedBudget
import ActivatedPayload
import ActivatedProtocol
import TriggerInitialization

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedComposition
open OpeningTransition OpeningActions InteractionActivation InteractionManaMenu

/-- Shared initialized structural conditions for activated and ordinary stacks.
    Arithmetic and complete transition closure remain separate obligations. -/
structure Domain (decks : Player → cards.Deck) (g : Game) : Prop where
  inventory : ActivatedInventory.Conserved decks g
  identities : InteractionIdentity.Fresh g
  allocation : InteractionObjectBudget.Budget g
  payload : ActivatedPayload.Supported g.stack.val
  protocol : InteractionInvariant.Protocol g
  triggers_empty : g.triggers.pending.val = []
  legacy : LegacyRegistry.Decks decks

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (fun p => OpeningRound.get decks (actorFin p))) :
    Game.new seed decks ⦃ g => Domain (fun p => OpeningRound.get decks (actorFin p)) g ⦄ := by
  apply WP.spec_mono (WP.spec_and (TriggerInitialization.initialized seed decks)
    (WP.spec_and (ActivatedInventory.initialized seed decks)
      (WP.spec_and (InteractionIdentity.initialized seed decks)
        (WP.spec_and (InteractionObjectBudget.initialized seed decks)
          (WP.spec_and (ActivatedPayload.initialized seed decks) (InteractionInvariant.initialized seed decks))))))
  rintro g ⟨triggers,h⟩
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,triggers.1,legacy⟩

@[step] theorem announces (decks : Player → cards.Deck) (g : Game) (p : Permanent) (payment : interaction.ManaPool)
    (targets : Targets) (ability : activated.Ability) (source : activated.Source)
    (paid : activated.Paid) (actions : alloc.vec.Vec Action)
    (domain : Domain decks g)
    (registered : p.card.val < 52)
    (definition : (Mana.facts p.card).ability = .Activated ability)
    (ho : g.outcome = none) (holder : g.priority.holder = g.actor)
    (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.Activate p.id payment targets ∈ actions.val)
    (hb : (seat g).board.length ≤ 40) (member : p ∈ (seat g).board.val)
    (unique : ∀ a ∈ (seat g).board.val, ∀ b ∈ (seat g).board.val, a.id = b.id → a = b)
    (ha : activated.Card.activation p.card = .ok (some ability))
    (hs : Permanent.activation_source p = .ok source)
    (hp : activated.Ability.prepare ability source (pool g) payment = .ok (some paid))
    (capacity : g.stack.length < Usize.max) :
    Game.apply g g.actor (.Activate p.id payment targets) ⦃ r =>
      r.1 = .Ok () ∧ Domain decks r.2 ⦄ := by
  have inventory := ActivatedInventory.preserves g p payment targets ability source paid actions
    ho holder hmenu hm hb member unique ha hs hp capacity
  have identities := ActivatedIdentity.preserves g p payment targets ability source paid actions
    domain.identities ho holder hmenu hm hb member unique ha hs hp capacity
  have allocation := ActivatedBudget.preserves g p payment targets ability source paid actions
    domain.allocation ho holder hmenu hm hb member unique ha hs hp capacity
  have payload := ActivatedPayload.preserves g p payment targets ability source paid actions
    domain.payload registered definition ho holder hmenu hm hb member unique ha hs hp capacity
  have protocol := ActivatedProtocol.preserves g p payment targets ability source paid actions
    domain.protocol ho holder hmenu hm hb member unique ha hs hp capacity
  have triggers : Game.apply g g.actor (.Activate p.id payment targets) ⦃ r => r.2.triggers.pending.val = [] ⦄ := by
    apply WP.spec_mono (ActivatedExecution.activates g p payment targets ability source paid actions
      ho holder hmenu hm hb member unique ha hs hp capacity)
    rintro r ⟨_,index,stack,_,_,state⟩
    rw [state]
    exact domain.triggers_empty
  apply WP.spec_mono (WP.spec_and triggers
    (WP.spec_and inventory (WP.spec_and identities (WP.spec_and allocation (WP.spec_and payload protocol)))))
  rintro r ⟨empty,h⟩
  refine ⟨h.1.1,?_,h.2.1.2,h.2.2.1.2,h.2.2.2.1.2,h.2.2.2.2.2,empty,domain.legacy⟩
  intro player
  rw [h.1.2 player]
  exact domain.inventory player

#print axioms initialized
#print axioms announces
end ActivatedComposition
