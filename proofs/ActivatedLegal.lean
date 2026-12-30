import ActivatedFullMenu
import SpellLegalMenu

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedLegal
open InteractionActivation

/-- Actual legal-menu generation discharges the ordering/source/payment
    prerequisites; physical inventory supplies card and board bounds. -/
@[step] theorem preserves (decks : Player → cards.Deck) (g : Game)
    (id : U8) (payment : interaction.ManaPool) (targets : Targets)
    (inventory : ActivatedInventory.Conserved decks g) (fresh : InteractionIdentity.Fresh g)
    (legacy : LegacyRegistry.Decks decks)
    (empty : g.triggers.pending.val = [])
    (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (holder : g.priority.holder = g.actor)
    (member : Action.Activate id payment targets ∈ SpellLegalMenu.menu g)
    (capacity : g.stack.length < Usize.max) :
    Game.apply g g.actor (.Activate id payment targets) ⦃ r =>
      r.1 = .Ok () ∧ ActivatedInventory.Conserved decks r.2 ⦄ := by
  have checked := SpellLegalMenu.from_physical_inventory decks g inventory fresh legacy empty live priority
  have returns {α : Type} {m : Result α} {P : α → Prop}
      (h : m ⦃ r => P r ⦄) : ∃ r, m = .ok r ∧ P r := by
    cases m using Result.cases <;> simp_all
  obtain ⟨actions,returned,_,ordered⟩ := returns checked
  have count := ActivatedInventory.seat_total decks g inventory g.actor
  rw [InteractionInventory.actor_seat] at count
  apply ActivatedFullMenu.menu_preserves decks g id payment targets actions inventory live holder
    returned (by simpa only [ordered] using member) (by omega)
  · intro p present
    apply ActivatedInventory.supported_legacy decks g inventory legacy g.actor
    simp [ActivatedInventory.inventory,InteractionInventory.seatCards,InteractionInventory.actor_seat]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p,present,rfl⟩)))
  · simpa only [InteractionInventory.actor_seat] using InteractionIdentity.board_unique g fresh g.actor
  · unfold SpellLegalMenu.menu at ordered
    split at ordered
    · exact Or.inl ordered
    · exact Or.inr ordered
  · exact capacity

#print axioms preserves
end ActivatedLegal
