import SharedDecisionReady
import SharedWindowShape
import SharedGlobalAccepted

open Aeneas Aeneas.Std mtg_engine
namespace SharedReadyWindow
noncomputable section

@[step] theorem accepted (decks : Fin 2 → cards.Deck) (g : Game)
    (before : SharedGlobal.Live decks g) (live : g.outcome = none) (action : Action)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (member : action ∈ actions.val) (within : SharedWindowHistory.Within g action) :
    Game.apply g g.actor action ⦃ r => r.2.outcome = none → SharedDecisionReady.Ready r.2 ⦄ := by
  have ordered := SharedGlobalMenu.total decks g (fun _ => before)
  rw [menu,WP.spec_ok] at ordered
  apply WP.spec_mono (WP.spec_and
    (SharedGlobalAccepted.accepted decks g before live action actions menu ordered member)
    (SharedWindowShape.accepted decks g before live action actions menu member within))
  intro r h alive
  exact SharedDecisionReady.priority r.2 (h.1.2 alive).flow
    (SharedWindowShape.retains_priority g r.2 h.2.1 (SharedWindowShape.priority decks g before action within))

#print axioms accepted
end
end SharedReadyWindow
