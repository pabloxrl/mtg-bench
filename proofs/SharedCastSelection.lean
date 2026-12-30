import SharedMenuMembership
import InteractionCastSelection

open Aeneas Aeneas.Std mtg_engine
namespace SharedCastSelection
open InteractionActivation

/-- The expanded ordinary menu supplies card index, timing, targets and payment
selection; tokens do not become hand cards or activate intrinsic source abilities. -/
theorem legal_spell (decks : Player → cards.Deck) (g : Game) (core : SharedCore.Core decks g)
    (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (action : Action) (kind : InteractionCastSelection.IsSpell action) (member : action ∈ actions.val) :
    InteractionHandCastMenu.HandAction (seat g).hand.val (pool g) (InteractionGameCastMenu.sorcery g)
      (InteractionTargetPool.targets g) (seat g).hand.length action := by
  have ordinary : ¬ TriggerMenu.PlacementChoice action := by
    cases action <;> simp_all [InteractionCastSelection.IsSpell,TriggerMenu.PlacementChoice]
  have empty := TriggerMenu.ordinary_empty g actions action live menu member ordinary
  have checked := SharedLegalMenu.from_core decks g core empty live priority
  rw [menu,WP.spec_ok] at checked
  rw [checked.2] at member
  apply InteractionCastSelection.member_spell g action kind
  apply SharedMenuMembership.ordinary g action (SharedMenuMembership.member decks g core action member)
  intro id payment targets eq
  subst action
  exact kind

#print axioms legal_spell
end SharedCastSelection
