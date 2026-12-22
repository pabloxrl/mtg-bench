import ActivatedGlobalAccepted

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedGlobalAPI
open ActivatedGlobal

def Legal (g : Game) (p : Player) (a : Action) : Prop :=
  g.outcome = none ∧ p = g.actor ∧ ∃ actions, InterfaceMenu.Menu g actions ∧ a ∈ actions

/-- The actual public transition accepts exactly the independently specified
    menu and player, preserves the initialized domain, and rejects atomically. -/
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
      obtain ⟨actions,actual,menu⟩ := InteractionEffects.exact_result _ _ (ActivatedGlobalMenu.total decks g h)
      by_cases member : a ∈ actions.val
      · apply WP.spec_mono (ActivatedGlobalAccepted.accepted decks g (h live) live a actions actual menu member)
        rintro ⟨result,r⟩ ⟨accepted,preserved⟩
        change result = .Ok () at accepted
        refine ⟨?_,?_,preserved⟩
        · simp only [accepted,true_iff]
          exact ⟨live,rfl,actions.val,menu,member⟩
        · intro error rejected
          rw [accepted] at rejected
          contradiction
      · have illegal : ∀ xs, InterfaceMenu.Menu g xs → a ∉ xs := by
          intro xs specified
          rw [← InterfaceMenu.unique menu specified]
          exact member
        apply WP.spec_mono (ActivatedGlobalMenu.rejected decks g h live a illegal)
        rintro ⟨result,r⟩ ⟨rejected,unchanged,preserved⟩
        change result = .Err (.IllegalAction a g.phase) at rejected
        have notLegal : ¬Legal g g.actor a := by
          rintro ⟨_,_,xs,specified,member⟩
          exact illegal xs specified member
        exact ⟨by simp [rejected,notLegal],fun _ _ => unchanged,preserved⟩
    · rw [OpeningAPI.wrong_player g p a live actor]
      simp [Legal,actor,h]

#print axioms applies
end ActivatedGlobalAPI
