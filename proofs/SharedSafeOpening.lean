import SharedSafeState
import SharedGlobal

open Aeneas Aeneas.Std mtg_engine
namespace SharedSafeOpening
open SharedGlobal OpeningTransition OpeningActions

 theorem openingSafe (decks : Fin 2 → cards.Deck) (g : Game) (h : OpeningInvariant.Inv decks g) :
    SharedSafeState.Valid (playerDecks decks) g :=
  SharedSafeState.fromCore _ g (SharedOpeningCore.core decks g h) (by simp [h.turn]) (by simp [h.turn])


@[step] theorem declaration (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (phase : g.phase = .Mulligan) (m : Bool)
    (legal : m = true → (OpeningRound.get g.mulligans (actorFin g.actor)).val < 7) :
    Game.apply g g.actor (if m then .Mulligan else .Keep) ⦃ r => r.1 = .Ok () ∧ SharedSafeState.Valid (playerDecks decks) r.2 ⦄ := by
  apply WP.spec_mono (OpeningInvariant.declaration_preserves (h.opening (Or.inl phase)) phase m legal)
  exact fun r result => ⟨result.1,openingSafe decks r.2 result.2.1⟩

@[step] theorem bottom (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (phase : g.phase = .Bottom) (index : Usize)
    (legal : index.val < (OpeningRound.get g.seats (actorFin g.actor)).hand.length) :
    Game.apply g g.actor (.Bottom index) ⦃ r => r.1 = .Ok () ∧ SharedSafeState.Valid (playerDecks decks) r.2 ⦄ := by
  apply WP.spec_mono (OpeningInvariant.bottom_preserves (h.opening (Or.inr phase)) phase index legal)
  exact fun r result => ⟨result.1,openingSafe decks r.2 result.2.1⟩

@[step] theorem concede (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g) (live : g.outcome = none)
    (actions : alloc.vec.Vec Action) (actual : Game.legal_actions g = .ok actions)
    (member : Action.Concede ∈ actions.val) :
    Game.apply g g.actor .Concede ⦃ r => r.1 = .Ok () ∧ SharedSafeState.Valid (playerDecks decks) r.2 ⦄ := by
  unfold Game.apply
  simp only [live,core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,
    ↓reduceIte,OpeningAPI.player_ne,ne_eq,not_true_eq_false,decide_false,bind_ok,actual]
  rw [contains_refines]
  simp [alloc.vec.Vec.deref,member,player_index_exact]
  exact SharedSafeState.outcome _ g _ (SharedSafeState.live decks g before live)


#print axioms declaration
#print axioms bottom
#print axioms concede
end SharedSafeOpening
