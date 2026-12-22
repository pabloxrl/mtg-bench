import ActivatedIdentity

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedBudget
open OpeningTransition OpeningActions InteractionActivation InteractionManaMenu

/-- Ability snapshots are excluded from physical inventory, while allocated
    objects are still bounded by the eighty physical cards. -/
theorem capacity (decks : Player → cards.Deck) (g : Game)
    (inventory : ActivatedInventory.Conserved decks g) (budget : InteractionObjectBudget.Budget g) :
    g.next_id.val ≤ 80 := by
  have one := ActivatedInventory.seat_total decks g inventory .One
  have two := ActivatedInventory.seat_total decks g inventory .Two
  simp [TwoDeck.atPlayer,TwoDeck.player] at one two
  simp [InteractionObjectBudget.Budget,InteractionObjectBudget.used] at budget
  omega

@[step] theorem preserves (g : Game) (p : Permanent) (payment : interaction.ManaPool)
    (targets : Targets) (ability : activated.Ability) (source : activated.Source)
    (paid : activated.Paid) (actions : alloc.vec.Vec Action)
    (budget : InteractionObjectBudget.Budget g)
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
      r.1 = .Ok () ∧ InteractionObjectBudget.Budget r.2 ⦄ := by
  apply WP.spec_mono (ActivatedExecution.activates g p payment targets ability source paid actions
    ho holder hmenu hm hb member unique ha hs hp capacity)
  intro r hr
  obtain ⟨ok,index,stack,selected,result,state⟩ := hr
  refine ⟨ok,?_⟩
  rw [state]
  have one := congrArg List.length (ActivatedInventory.committed_identities g p index paid stack selected .One)
  have two := congrArg List.length (ActivatedInventory.committed_identities g p index paid stack selected .Two)
  simp only [List.length_map] at one two
  cases actor : g.actor <;>
    simp [InteractionObjectBudget.Budget,InteractionObjectBudget.used,actorIndex,seat,
      actor,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] at one two budget ⊢ <;> omega

#print axioms capacity
#print axioms preserves
end ActivatedBudget
