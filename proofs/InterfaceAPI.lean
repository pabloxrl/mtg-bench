import InterfacePreserve
import InterfaceInformation

open Aeneas Aeneas.Std mtg_engine
namespace InterfaceAPI

abbrev Legal := ActivatedGlobalAPI.Legal

/-- Typed rejection is total and atomic, including wrong-player and post-game calls. -/
theorem apply_exact {decks g} (h : InterfaceSafety.Domain decks g) (p : Player) (a : Action) :
    Game.apply g p a ⦃ r =>
      (r.1 = .Ok () ↔ Legal g p a) ∧ (∀ error, r.1 = .Err error → r.2 = g) ⦄ := by
  apply WP.spec_mono (ActivatedGlobalAPI.applies decks g h p a)
  exact fun r result => ⟨result.1,result.2.1⟩

/-- Membership remains exact for the ordered actual menu, including activations. -/
theorem menu_iff {decks g} (h : InterfaceSafety.Domain decks g) (p : Player) (a : Action) :
    Game.legal_actions g ⦃ actions =>
      Legal g p a ↔ g.outcome = none ∧ p = g.actor ∧ a ∈ actions.val ⦄ := by
  apply WP.spec_mono (ActivatedGlobalMenu.total decks g h)
  intro actions menu
  constructor
  · rintro ⟨live,actor,xs,specified,member⟩
    exact ⟨live,actor,by simpa only [InterfaceMenu.unique specified menu] using member⟩
  · rintro ⟨live,actor,member⟩
    exact ⟨live,actor,actions.val,menu,member⟩

theorem preserves {decks g} (h : InterfaceSafety.Domain decks g) (p : Player) (a : Action) :
    Game.apply g p a ⦃ r => InterfaceSafety.Domain decks r.2 ⦄ := by
  apply WP.spec_mono (ActivatedGlobalAPI.applies decks g h p a)
  exact fun r result => result.2.2

end InterfaceAPI
