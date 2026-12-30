import SharedGlobalAccepted
import SharedInterfaceUnique

open Aeneas Aeneas.Std mtg_engine
namespace SharedGlobalAPI
open SharedGlobal

/-- The independent ordered phase/target menu and actor relation. This
specification does not invoke the extracted decision or transition functions. -/
def Legal (g : Game) (p : Player) (a : Action) : Prop :=
  g.outcome = none ∧ p = g.actor ∧ ∃ actions, SharedInterfaceMenu.Menu g actions ∧ a ∈ actions

@[step] theorem rejected (g : Game) (live : g.outcome = none) (a : Action)
    (actions : alloc.vec.Vec Action) (actual : Game.legal_actions g = .ok actions)
    (absent : a ∉ actions.val) :
    Game.apply g g.actor a ⦃ r => r.1 = .Err (.IllegalAction a g.phase) ∧ r.2 = g ⦄ := by
  unfold Game.apply
  simp only [live,core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,
    ↓reduceIte,OpeningAPI.player_ne,ne_eq,not_true_eq_false,decide_false,bind_ok,actual]
  rw [OpeningActions.contains_refines]
  simp [alloc.vec.Vec.deref,absent]

/-- Every public call terminates, legal choices preserve the initialized shared
contract, and every rejected request preserves the entire state. -/
@[step] theorem applies (decks : Fin 2 → cards.Deck) (g : Game) (h : Inv decks g)
    (p : Player) (a : Action) :
    Game.apply g p a ⦃ r =>
      (r.1 = .Ok () ↔ Legal g p a) ∧
      (∀ error, r.1 = .Err error → r.2 = g) ∧ Inv decks r.2 ⦄ := by
  cases live : g.outcome with
  | some outcome =>
    rw [OpeningAPI.game_over g p a (by simp [live])]
    simp [Legal,live,h]
  | none =>
    by_cases actor : p = g.actor
    · subst p
      obtain ⟨actions,actual,menu⟩ := InteractionEffects.exact_result _ _ (SharedGlobalMenu.total decks g h)
      by_cases member : a ∈ actions.val
      · apply WP.spec_mono (SharedGlobalAccepted.accepted decks g (h live) live a actions actual menu member)
        rintro ⟨result,r⟩ ⟨accepted,preserved⟩
        change result = .Ok () at accepted
        refine ⟨?_,?_,preserved⟩
        · simp only [accepted,true_iff]
          exact ⟨live,rfl,actions.val,menu,member⟩
        · intro error rejected
          rw [accepted] at rejected
          contradiction
      · apply WP.spec_mono (rejected g live a actions actual member)
        rintro ⟨result,r⟩ ⟨denied,unchanged⟩
        change result = .Err (.IllegalAction a g.phase) at denied
        change r = g at unchanged
        have notLegal : ¬Legal g g.actor a := by
          rintro ⟨_,_,xs,specified,inside⟩
          have same := SharedInterfaceUnique.menu_unique specified menu
          exact member (by simpa only [same] using inside)
        exact ⟨by simp [denied,notLegal],fun _ _ => unchanged,by simpa only [unchanged] using h⟩
    · rw [OpeningAPI.wrong_player g p a live actor]
      simp [Legal,actor,h]

#print axioms rejected
#print axioms applies
end SharedGlobalAPI
