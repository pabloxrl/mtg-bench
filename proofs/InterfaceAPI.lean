import InterfacePreserve
import InterfaceInformation

open Aeneas Aeneas.Std mtg_engine
namespace InterfaceAPI

def Legal (g : Game) (p : Player) (a : Action) : Prop :=
  g.outcome = none ∧ p = g.actor ∧ ∃ actions, InterfaceMenu.Menu g actions ∧ a ∈ actions

/-- The public API is total on the established domain, accepts exactly the
    phase/actor rules, and returns the identical full state on any rejection. -/
theorem apply_exact {decks g} (h : InterfaceSafety.Domain decks g) (p : Player) (a : Action) :
    Game.apply g p a ⦃ r =>
      (r.1 = .Ok () ↔ Legal g p a) ∧
      (∀ error, r.1 = .Err error → r.2 = g) ⦄ := by
  cases ho : g.outcome with
  | some o =>
    rw [OpeningAPI.game_over g p a (by simp [ho])]
    simp [Legal,ho]
  | none =>
    by_cases hp : p = g.actor
    · subst p
      obtain ⟨actions,hmenu,hm⟩ := InterfaceClone.returns (InterfaceMenu.total h.state.toInv)
      by_cases ha : a ∈ actions.val
      · apply WP.spec_mono (InterfaceSafety.accepted h ho actions.val hm a ha)
        rintro ⟨result,r⟩ ⟨hok,_⟩
        change result = .Ok () at hok
        simp only [hok,reduceCtorEq,false_implies,implies_true,and_true,true_iff]
        exact ⟨ho,rfl,actions.val,hm,ha⟩
      · have hn : ∀ xs, InterfaceMenu.Menu g xs → a ∉ xs := by
          intro xs hx
          rw [← InterfaceInformation.menu_unique hm hx]
          exact ha
        apply WP.spec_mono (InterfaceMenu.rejected h.state.toInv ho a hn)
        rintro ⟨result,r⟩ ⟨herr,he⟩
        change result = .Err (.IllegalAction a g.phase) at herr
        change r = g at he
        have hnlegal : ¬Legal g g.actor a := by
          rintro ⟨_,_,xs,hx,hmem⟩
          exact hn xs hx hmem
        simp [herr,he,hnlegal]
    · rw [OpeningAPI.wrong_player g p a ho hp]
      simp [Legal,hp]

/-- Menu membership is sound and complete for a single API substep. Whole
    declarations are covered separately by constructive finite histories. -/
theorem menu_iff {decks g} (h : InterfaceSafety.Domain decks g) (p : Player) (a : Action) :
    Game.legal_actions g ⦃ actions =>
      Legal g p a ↔ g.outcome = none ∧ p = g.actor ∧ a ∈ actions.val ⦄ := by
  apply WP.spec_mono (InterfaceMenu.total h.state.toInv)
  intro actions hm
  constructor
  · rintro ⟨ho,hp,xs,hx,ha⟩
    exact ⟨ho,hp,by simpa [InterfaceInformation.menu_unique hx hm] using ha⟩
  · rintro ⟨ho,hp,ha⟩
    exact ⟨ho,hp,actions.val,hm,ha⟩


theorem preserves {decks g} (h : InterfaceSafety.Domain decks g) (p : Player) (a : Action) :
    Game.apply g p a ⦃ r => InterfaceSafety.Domain decks r.2 ⦄ := by
  cases ho : g.outcome with
  | some o =>
    rw [OpeningAPI.game_over g p a (by simp [ho])]
    simpa using h
  | none =>
    by_cases hp : p = g.actor
    · subst p
      obtain ⟨actions,_,hm⟩ := InterfaceClone.returns (InterfaceMenu.total h.state.toInv)
      by_cases ha : a ∈ actions.val
      · apply WP.spec_mono (InterfacePreserve.accepted h ho actions.val hm a ha)
        intro r hr; exact hr.2
      · have hn : ∀ xs, InterfaceMenu.Menu g xs → a ∉ xs := by
          intro xs hx
          rw [← InterfaceInformation.menu_unique hm hx]
          exact ha
        apply WP.spec_mono (InterfaceMenu.rejected h.state.toInv ho a hn)
        intro r hr; rw [hr.2]; exact h
    · rw [OpeningAPI.wrong_player g p a ho hp]
      simpa using h

end InterfaceAPI
