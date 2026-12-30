import SharedActionAccepted
import SharedGlobalAPI
import ActivatedPriorityEffect

open Aeneas Aeneas.Std mtg_engine
namespace SharedEffectAPI

/-- Independent accepted effects, precise acceptance and atomic rejection. -/
def ResultSpec (g : Game) (p : Player) (action : Action)
    (result : core.result.Result Unit errors.ActionError) (after : Game) : Prop :=
  (result = .Ok () ↔ SharedGlobalAPI.Legal g p action) ∧
  (result = .Ok () → SharedActionEffect.Effect g action after) ∧
  (∀ error, result = .Err error → after = g)

@[step] theorem accepted (decks : Fin 2 → cards.Deck) (g : Game)
    (before : SharedGlobal.Live decks g) (live : g.outcome = none) (action : Action)
    (actions : alloc.vec.Vec Action) (actual : Game.legal_actions g = .ok actions)
    (menu : SharedInterfaceMenu.Menu g actions.val) (member : action ∈ actions.val) :
    Game.apply g g.actor action ⦃ r => SharedActionEffect.Effect g action r.2 ⦄ := by
  by_cases concede : action = .Concede
  · subst action
    exact ActivatedPriorityEffect.concede g live actions actual member
  · exact SharedActionAccepted.accepted decks g before live action actions actual menu member concede

@[step] theorem applies (decks : Fin 2 → cards.Deck) (g : Game) (before : SharedGlobal.Inv decks g)
    (p : Player) (action : Action) :
    Game.apply g p action ⦃ r => ResultSpec g p action r.1 r.2 ∧ SharedGlobal.Inv decks r.2 ⦄ := by
  have global := SharedGlobalAPI.applies decks g before p action
  by_cases legal : SharedGlobalAPI.Legal g p action
  · obtain ⟨live,actor,xs,specified,member⟩ := legal
    subst p
    obtain ⟨actions,actual,menu⟩ := InteractionEffects.exact_result _ _ (SharedGlobalMenu.total decks g before)
    have same := SharedInterfaceUnique.menu_unique specified menu
    have effect := accepted decks g (before live) live action actions actual menu
      (by simpa only [same] using member)
    apply WP.spec_mono (WP.spec_and global effect)
    rintro r ⟨⟨allowed,atomic,preserved⟩,effect⟩
    exact ⟨⟨allowed,fun _ => effect,atomic⟩,preserved⟩
  · apply WP.spec_mono global
    rintro r ⟨allowed,atomic,preserved⟩
    exact ⟨⟨allowed,fun ok => False.elim (legal (allowed.mp ok)),atomic⟩,preserved⟩

#print axioms accepted
#print axioms applies
end SharedEffectAPI
