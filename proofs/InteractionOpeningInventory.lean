import InteractionInventory

open Aeneas Aeneas.Std mtg_engine

namespace InteractionOpeningInventory
open OpeningTransition InteractionInventory

theorem conserved (decks : Fin 2 → cards.Deck) (g : Game) (h : OpeningInvariant.Inv decks g) :
    Conserved (fun p => decks (actorFin p)) g := by
  intro p
  have hs := h.seats (actorFin p)
  have seat_eq : TwoDeck.atPlayer g.seats (TwoDeck.player p) = OpeningRound.get g.seats (actorFin p) := by
    cases p <;> rfl
  unfold inventory
  rw [seat_eq]
  simp only [seatCards, hs.graveyard, hs.board, h.stack, stackCards,
    List.filter_nil, List.map_nil, List.append_nil]
  exact hs.cards

@[step] theorem declaration (decks : Fin 2 → cards.Deck) (g : Game)
    (h : OpeningInvariant.Inv decks g) (hp : g.phase = .Mulligan) (m : Bool)
    (hlegal : m = true → (OpeningRound.get g.mulligans (actorFin g.actor)).val < 7) :
    Game.apply g g.actor (if m then .Mulligan else .Keep) ⦃ r =>
      r.1 = .Ok () ∧ Conserved (fun p => decks (actorFin p)) r.2 ∧ InteractionInvariant.Protocol r.2 ⦄ := by
  apply WP.spec_mono (OpeningInvariant.declaration_preserves h hp m hlegal)
  intro r hr
  exact ⟨hr.1, conserved decks r.2 hr.2.1, InteractionInvariant.opening decks r.2 hr.2.1⟩

@[step] theorem bottom (decks : Fin 2 → cards.Deck) (g : Game)
    (h : OpeningInvariant.Inv decks g) (hp : g.phase = .Bottom) (index : Usize)
    (hi : index.val < (OpeningRound.get g.seats (actorFin g.actor)).hand.length) :
    Game.apply g g.actor (.Bottom index) ⦃ r =>
      r.1 = .Ok () ∧ Conserved (fun p => decks (actorFin p)) r.2 ∧ InteractionInvariant.Protocol r.2 ⦄ := by
  apply WP.spec_mono (OpeningInvariant.bottom_preserves h hp index hi)
  intro r hr
  exact ⟨hr.1, conserved decks r.2 hr.2.1, InteractionInvariant.opening decks r.2 hr.2.1⟩

end InteractionOpeningInventory
