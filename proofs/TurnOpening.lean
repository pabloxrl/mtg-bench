import TurnPreserve

open Aeneas Aeneas.Std mtg_engine
namespace TurnOpening
open Opening OpeningRound OpeningInvariant OpeningTransition

theorem from_opening {decks g} (h : OpeningInvariant.Inv decks g)
    (legacy : ∀ i, LegacyRegistry.Deck (decks i)) :
    TurnPreserve.Inv (fun p => deckWhite (decks (finPlayer p))) g :=
  ⟨DeploymentInvariant.from_opening h legacy,
    TurnPreserve.opening_budget (DeploymentInvariant.from_opening h legacy) h.turn,SpellBoardTypes.opening _ g h⟩

theorem declaration {decks g} (h : OpeningInvariant.Inv decks g)
    (legacy : ∀ i, LegacyRegistry.Deck (decks i)) (hp : g.phase = .Mulligan) (m : Bool)
    (hl : m = true → (get g.mulligans (actorFin g.actor)).val < 7) :
    Game.apply g g.actor (if m then .Mulligan else .Keep) ⦃ r => r.1 = .Ok () ∧
      OpeningInvariant.Inv decks r.2 ∧
      TurnPreserve.Inv (fun p => deckWhite (decks (finPlayer p))) r.2 ⦄ := by
  apply WP.spec_mono (OpeningInvariant.declaration_preserves h hp m hl)
  rintro ⟨result,r⟩ ⟨hok,hi,_⟩
  exact ⟨hok,hi,from_opening hi legacy⟩

theorem bottom {decks g} (h : OpeningInvariant.Inv decks g)
    (legacy : ∀ i, LegacyRegistry.Deck (decks i)) (hp : g.phase = .Bottom)
    (i : Usize) (hi : i.val < (get g.seats (actorFin g.actor)).hand.length) :
    Game.apply g g.actor (.Bottom i) ⦃ r => r.1 = .Ok () ∧
      OpeningInvariant.Inv decks r.2 ∧
      TurnPreserve.Inv (fun p => deckWhite (decks (finPlayer p))) r.2 ⦄ := by
  apply WP.spec_mono (OpeningInvariant.bottom_preserves h hp i hi)
  rintro ⟨result,r⟩ ⟨hok,hinv,_⟩
  exact ⟨hok,hinv,from_opening hinv legacy⟩

/-- Completed opening opens the first upkeep window without drawing. The
    first upkeep boundary separately skips the draw. -/
theorem first_draw_skip (g : Game)
    (hb0 : g.bottom.val[0].val = 0) (hb1 : g.bottom.val[1].val = 0)
    (hk0 : g.kept.val[0] = true) (hk1 : g.kept.val[1] = true) :
    Game.advance_mulligan g = .ok {g with
      phase := .Main1,actor := g.active, priority_point := some .Upkeep, priority := ⟨g.active,g.active,false⟩} := by
  rw [Mulligan.advance_exact]
  simp [Mulligan.advanceGame,hb0,hb1,hk0,hk1]

end TurnOpening
