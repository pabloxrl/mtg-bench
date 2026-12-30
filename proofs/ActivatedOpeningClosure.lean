import ActivatedDiscardClosure

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedOpeningClosure
open OpeningTransition

theorem domain (decks : Fin 2 → cards.Deck) (g : Game) (h : OpeningInvariant.Inv decks g)
    (legacy : LegacyRegistry.Decks (fun p => decks (actorFin p))) :
    ActivatedResponseDomain.Domain (fun p => decks (actorFin p)) g := by
  refine ⟨⟨⟨⟨⟨ActivatedOpening.domain decks g h legacy,ActivatedDrawClock.opening decks g h⟩,
    ActivatedCombatMembership.empty g h.combat⟩,?_⟩,?_⟩,ActivatedAllocations.empty g h.combat⟩
  · intro _
    apply InteractionCombatClock.from_legacy g
    apply AdvancedClock.initial g
    intro player
    cases player
    · exact (h.seats 0).life
    · exact (h.seats 1).life
  · intro i p hp
    have board := (h.seats i).board
    change g.seats.val[i.val].board.val = [] at board
    rw [board] at hp
    contradiction

@[step] theorem declaration (decks : Fin 2 → cards.Deck) (g : Game)
    (h : OpeningInvariant.Inv decks g)
    (legacy : LegacyRegistry.Decks (fun p => decks (actorFin p))) (phase : g.phase = .Mulligan) (m : Bool)
    (legal : m = true → (OpeningRound.get g.mulligans (actorFin g.actor)).val < 7) :
    Game.apply g g.actor (if m then .Mulligan else .Keep) ⦃ r =>
      r.1 = .Ok () ∧ OpeningInvariant.Inv decks r.2 ∧
        ActivatedResponseDomain.Domain (fun p => decks (actorFin p)) r.2 ⦄ := by
  apply WP.spec_mono (OpeningInvariant.declaration_preserves h phase m legal)
  exact fun r result => ⟨result.1,result.2.1,domain decks r.2 result.2.1 legacy⟩

@[step] theorem bottom (decks : Fin 2 → cards.Deck) (g : Game)
    (h : OpeningInvariant.Inv decks g)
    (legacy : LegacyRegistry.Decks (fun p => decks (actorFin p))) (phase : g.phase = .Bottom) (index : Usize)
    (legal : index.val < (OpeningRound.get g.seats (actorFin g.actor)).hand.length) :
    Game.apply g g.actor (.Bottom index) ⦃ r =>
      r.1 = .Ok () ∧ OpeningInvariant.Inv decks r.2 ∧
        ActivatedResponseDomain.Domain (fun p => decks (actorFin p)) r.2 ⦄ := by
  apply WP.spec_mono (OpeningInvariant.bottom_preserves h phase index legal)
  exact fun r result => ⟨result.1,result.2.1,domain decks r.2 result.2.1 legacy⟩

#print axioms domain
#print axioms declaration
#print axioms bottom
end ActivatedOpeningClosure
