import SharedActionEffect

open Aeneas Aeneas.Std mtg_engine
namespace SharedActionOpening

@[step] theorem accepted (decks : Fin 2 → cards.Deck) (g : Game)
    (before : SharedGlobal.Live decks g) (phase : g.phase = .Mulligan) (m : Bool)
    (legal : m = true → (OpeningRound.get g.mulligans (OpeningTransition.actorFin g.actor)).val < 7) :
    Game.apply g g.actor (if m then .Mulligan else .Keep) ⦃ r =>
      SharedActionEffect.Effect g (if m then .Mulligan else .Keep) r.2 ⦄ := by
  have opened := before.opening (Or.inl phase)
  apply WP.spec_mono (OpeningInvariant.declaration_preserves opened phase m legal)
  intro r h
  cases m <;> simpa only [Bool.false_eq_true,↓reduceIte,SharedActionEffect.Effect] using h.2.2

@[step] theorem bottom (decks : Fin 2 → cards.Deck) (g : Game)
    (before : SharedGlobal.Live decks g) (phase : g.phase = .Bottom) (index : Usize)
    (legal : index.val < (OpeningRound.get g.seats (OpeningTransition.actorFin g.actor)).hand.length) :
    Game.apply g g.actor (.Bottom index) ⦃ r => SharedActionEffect.Effect g (.Bottom index) r.2 ⦄ := by
  have opened := before.opening (Or.inr phase)
  apply WP.spec_mono (OpeningInvariant.bottom_preserves opened phase index legal)
  exact fun r h => h.2.2

#print axioms accepted
#print axioms bottom
end SharedActionOpening
