import SharedSafeAccepted
import SharedGlobalAPI
import SharedSafeOpening

open Aeneas Aeneas.Std mtg_engine
namespace SharedSafeAPI
open SharedGlobal

/-- Unlike the decision invariant, diagnostic safety also holds after a game
ends. Rejected calls retain both parts because they retain the entire state. -/
structure Inv (decks : Fin 2 → cards.Deck) (g : Game) : Prop where
  live : SharedGlobal.Inv decks g
  safe : SharedSafeState.Valid (playerDecks decks) g

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Inv (OpeningRound.get decks) g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  exact fun g h => ⟨fun _ => SharedGlobal.opening _ _ h,SharedSafeOpening.openingSafe _ _ h⟩

@[step] theorem applies (decks : Fin 2 → cards.Deck) (g : Game) (h : Inv decks g)
    (p : Player) (a : Action) :
    Game.apply g p a ⦃ r =>
      (r.1 = .Ok () ↔ SharedGlobalAPI.Legal g p a) ∧
      (∀ error, r.1 = .Err error → r.2 = g) ∧ Inv decks r.2 ⦄ := by
  have global := SharedGlobalAPI.applies decks g h.live p a
  by_cases legal : SharedGlobalAPI.Legal g p a
  · obtain ⟨live,actor,xs,specified,member⟩ := legal
    subst p
    obtain ⟨actions,actual,menu⟩ := InteractionEffects.exact_result _ _ (SharedGlobalMenu.total decks g h.live)
    have same := SharedInterfaceUnique.menu_unique specified menu
    have safety := SharedSafeAccepted.accepted decks g (h.live live) live a actions actual menu
      (by simpa only [same] using member)
    apply WP.spec_mono (WP.spec_and global safety)
    rintro r ⟨⟨accepted,atomic,preserved⟩,ok,safe⟩
    exact ⟨accepted,atomic,preserved,safe⟩
  · apply WP.spec_mono global
    rintro ⟨result,r⟩ ⟨accepted,atomic,preserved⟩
    have unchanged : r = g := by
      cases eq : result with
      | Ok unit => exact False.elim (legal (accepted.mp (by cases unit; exact eq)))
      | Err error => exact atomic error eq
    exact ⟨accepted,atomic,preserved,by simpa only [unchanged] using h.safe⟩

#print axioms initialized
#print axioms applies
end SharedSafeAPI
