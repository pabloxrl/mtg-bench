import InterfaceSafety

open Aeneas Aeneas.Std mtg_engine
namespace InterfacePreserve

/-- Every legal decision preserves the complete initialized public domain. -/
theorem accepted {decks g} (h : InterfaceSafety.Domain decks g) (live : g.outcome = none)
    (actions : List Action) (menu : InterfaceMenu.Menu g actions) (action : Action) (member : action ∈ actions) :
    Game.apply g g.actor action ⦃ r => r.1 = .Ok () ∧ InterfaceSafety.Domain decks r.2 ⦄ :=
  InterfaceSafety.accepted h live actions menu action member

end InterfacePreserve
