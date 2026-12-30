import SharedReadyAccepted
import SharedGlobalAPI
import ActivatedPriorityEffect

open Aeneas Aeneas.Std mtg_engine
namespace SharedReadyAPI

structure Inv (decks : Fin 2 → cards.Deck) (g : Game) : Prop where
  live : SharedGlobal.Inv decks g
  ready : g.outcome = none → SharedDecisionReady.Ready g

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Inv (OpeningRound.get decks) g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  exact fun g h => ⟨fun _ => SharedGlobal.opening _ _ h,fun _ => SharedDecisionReady.opening _ _ h⟩

@[step] theorem accepted (decks : Fin 2 → cards.Deck) (g : Game)
    (before : SharedGlobal.Live decks g) (live : g.outcome = none) (action : Action)
    (actions : alloc.vec.Vec Action) (actual : Game.legal_actions g = .ok actions)
    (menu : SharedInterfaceMenu.Menu g actions.val) (member : action ∈ actions.val) :
    Game.apply g g.actor action ⦃ r => r.2.outcome = none → SharedDecisionReady.Ready r.2 ⦄ := by
  by_cases concede : action = .Concede
  · subst action
    apply WP.spec_mono (ActivatedPriorityEffect.concede g live actions actual member)
    intro r effect alive
    simp only [ActivatedPriorityEffect.Effect] at effect
    rw [effect] at alive
    contradiction
  · exact SharedReadyAccepted.accepted decks g before live action actions actual menu member concede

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
    have readiness := accepted decks g (h.live live) live a actions actual menu
      (by simpa only [same] using member)
    apply WP.spec_mono (WP.spec_and global readiness)
    rintro r ⟨⟨accepted,atomic,preserved⟩,ready⟩
    exact ⟨accepted,atomic,preserved,ready⟩
  · apply WP.spec_mono global
    rintro ⟨result,r⟩ ⟨accepted,atomic,preserved⟩
    have unchanged : r = g := by
      cases eq : result with
      | Ok unit => exact False.elim (legal (accepted.mp (by cases unit; exact eq)))
      | Err error => exact atomic error eq
    exact ⟨accepted,atomic,preserved,by simpa only [unchanged] using h.ready⟩

#print axioms initialized
#print axioms accepted
#print axioms applies
end SharedReadyAPI
