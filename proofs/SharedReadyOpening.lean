import SharedDecisionReady

open Aeneas Aeneas.Std mtg_engine
namespace SharedReadyOpening

@[step] theorem accepted (decks : Fin 2 → cards.Deck) (g : Game)
    (before : SharedGlobal.Live decks g) (phase : g.phase = .Mulligan) (m : Bool)
    (legal : m = true → (OpeningRound.get g.mulligans (OpeningTransition.actorFin g.actor)).val < 7) :
    Game.apply g g.actor (if m then .Mulligan else .Keep) ⦃ r =>
      r.2.outcome = none → SharedDecisionReady.Ready r.2 ⦄ := by
  have opened := before.opening (Or.inl phase)
  apply WP.spec_mono (OpeningInvariant.declaration_preserves opened phase m legal)
  exact fun r h _ => SharedDecisionReady.opening decks r.2 h.2.1

@[step] theorem bottom (decks : Fin 2 → cards.Deck) (g : Game)
    (before : SharedGlobal.Live decks g) (phase : g.phase = .Bottom) (index : Usize)
    (legal : index.val < (OpeningRound.get g.seats (OpeningTransition.actorFin g.actor)).hand.length) :
    Game.apply g g.actor (.Bottom index) ⦃ r => r.2.outcome = none → SharedDecisionReady.Ready r.2 ⦄ := by
  have opened := before.opening (Or.inr phase)
  apply WP.spec_mono (OpeningInvariant.bottom_preserves opened phase index legal)
  exact fun r h _ => SharedDecisionReady.opening decks r.2 h.2.1

#print axioms accepted
#print axioms bottom
end SharedReadyOpening
