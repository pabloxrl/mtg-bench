import InteractionCastSelection

open Aeneas Aeneas.Std mtg_engine
namespace InteractionCastComposition
open OpeningTransition InteractionActivation InteractionInventory InteractionComposition

/-- The state committed by the extracted cast transitions. -/
def committed (g : Game) (hand : alloc.vec.Vec cards.Card) (stack : alloc.vec.Vec StackSpell)
    (next : interaction.ManaPool) : Game :=
  {g with seats := g.seats.set (actorIndex g.actor) {seat g with hand := hand}, mana := g.mana.set (actorIndex g.actor) next, stack := stack, priority := {g.priority with passed := false}}

theorem preserves (decks : Player → cards.Deck) (g : Game) (h : Domain decks g)
    (i : Usize) (targets : Targets) (hi : i.val < (seat g).hand.length)
    (hand : alloc.vec.Vec cards.Card) (stack : alloc.vec.Vec StackSpell) (next : interaction.ManaPool)
    (hh : hand.val = (seat g).hand.val.eraseIdx i.val)
    (hs : stack.val = g.stack.val ++ [{ability := none, card := (seat g).hand.val[i.val]'hi, controller := g.actor, targets := targets}]) :
    Domain decks (committed g hand stack next) := by
  constructor
  · intro player
    exact (cast_inventory g i targets hi hand stack hh hs next player).trans (h.conserved player)
  · cases ha : g.actor <;> simpa [committed, InteractionObjectBudget.Budget, InteractionObjectBudget.used,
      actorIndex, seat, ha, Array.set_val_eq] using h.allocation
  · constructor
    · cases ha : g.actor <;> simpa [committed, InteractionIdentity.ids,
        actorIndex, seat, ha, Array.set_val_eq] using h.identities.below
    · cases ha : g.actor <;> simpa [committed, InteractionIdentity.ids,
        actorIndex, seat, ha, Array.set_val_eq] using h.identities.unique
  · intro player
    cases ha : g.actor <;> cases player
    all_goals simp [committed, actorIndex, seat, ha, TwoDeck.atPlayer, TwoDeck.player, Array.set_val_eq]
    · exact h.supported .One
    · exact h.supported .Two
    · exact h.supported .One
    · exact h.supported .Two
  · exact ⟨h.protocol.active, h.protocol.owner⟩
  · have objects : SpellResource.objects (committed g hand stack next) = SpellResource.objects g := by
      cases ha : g.actor <;> simp [SpellResource.objects,committed,actorIndex,seat,ha,Array.set_val_eq]
    have grave : SpellResource.graveCredit (committed g hand stack next) = SpellResource.graveCredit g := by
      cases ha : g.actor <;> simp [SpellResource.graveCredit,committed,actorIndex,seat,ha,Array.set_val_eq]
    constructor
    · simpa only [objects] using h.resources.nonnegative
    · simpa only [SpellResource.power,objects,grave] using h.resources.power
    · simpa only [SpellResource.toughness,objects,grave] using h.resources.toughness
  · exact h.triggers_empty
  · exact h.legacy

/-- A legal creature-cast menu entry commits an accepted chosen payment and
    stack object while preserving the initialized shared structural domain. -/
@[step] theorem paid (decks : Player → cards.Deck) (g : Game) (h : Domain decks g)
    (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (i : Usize) (pay : interaction.ManaPool) (hm : Action.CastPaid i pay ∈ actions.val) :
    Game.apply g g.actor (.CastPaid i pay) ⦃ r => r.1 = .Ok () ∧ Domain decks r.2 ⦄ := by
  have offered := InteractionCastSelection.legal_spell decks g h live priority actions menu (.CastPaid i pay) trivial hm
  obtain ⟨hi, eligible, payable, nondamage⟩ := InteractionCastSelection.paid _ _ _ _ _ i pay offered
  obtain ⟨next, accepted⟩ := InteractionCastSelection.payment _ pay _ payable
  have cost : (seat g).hand.val[i.val]! = (seat g).hand.val[i.val]'hi := by
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [cost] at accepted
  obtain ⟨hh, hc, hs⟩ := cast_bounds decks g h.conserved i hi
  apply WP.spec_mono (InteractionCasting.creature_cast g i pay next actions live (h.protocol.owner priority) menu hm hh hi hc hs accepted)
  intro r hr
  obtain ⟨hok, hand, stack, hhand, hstack, he⟩ := hr
  refine ⟨hok, ?_⟩
  rw [he]
  exact preserves decks g h i .None hi hand stack next hhand hstack

/-- A legal targeted-cast entry commits its announced targets and explicit
    payment. The payment-success equation is derived from the actual menu. -/
@[step] theorem targeted (decks : Player → cards.Deck) (g : Game) (h : Domain decks g)
    (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (i : Usize) (pay : interaction.ManaPool) (targets : Targets)
    (hm : Action.CastTargeted i pay targets ∈ actions.val) :
    Game.apply g g.actor (.CastTargeted i pay targets) ⦃ r => r.1 = .Ok () ∧ Domain decks r.2 ⦄ := by
  have offered := InteractionCastSelection.legal_spell decks g h live priority actions menu (.CastTargeted i pay targets) trivial hm
  obtain ⟨hi, eligible, payable, two, announced⟩ := InteractionCastSelection.targeted _ _ _ _ _ i pay targets offered
  obtain ⟨next, accepted⟩ := InteractionCastSelection.payment _ pay _ payable
  have cost : (seat g).hand.val[i.val]! = (seat g).hand.val[i.val]'hi := by
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [cost] at accepted
  obtain ⟨hh, hc, hs⟩ := cast_bounds decks g h.conserved i hi
  apply WP.spec_mono (InteractionCasting.targeted_cast g i pay next targets actions live (h.protocol.owner priority) menu hm hh hi hc hs accepted)
  intro r hr
  obtain ⟨hok, hand, stack, hhand, hstack, he⟩ := hr
  refine ⟨hok, ?_⟩
  rw [he]
  exact preserves decks g h i targets hi hand stack next hhand hstack

end InteractionCastComposition
