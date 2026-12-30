import Diagnostics
import PrioritySpell
import AllocationMatrix
import AttackBatch
import BlockBatch
import TerminalLife

open Aeneas Aeneas.Std mtg_engine
namespace Ruleset

/-- Final typed-API composition over every finite reachable history and all
supported forty-card deck compositions. The caller supplies no state invariant. Successful
computation, complete rules effects, rejection atomicity, observation and the
next-call preconditions all follow from initialization and preservation.
The separately registered abstraction roots specify the exact mana/priority/
substep projections; this does not assert raw observation equality after waste. -/
theorem checked (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (past : List (Player × Action)) (viewer : Player) :
    (do let initial ← Game.new seed decks
        let g ← InterfaceReplay.replay initial past
        let observation ← Game.observe g viewer
        .ok (g,observation)) ⦃ r =>
      (∃ initial, Composition.Initial seed decks initial ∧ Composition.History initial past r.1) ∧
      InterfaceSafety.Domain (OpeningRound.get decks) r.1 ∧
      Composition.ObservationSpec r.1 viewer r.2 ∧
      (Game.legal_actions r.1 ⦃ actions => InterfaceMenu.Menu r.1 actions.val ⦄) ∧
      (∀ p a, Game.apply r.1 p a ⦃ next => Composition.Step r.1 p a next.1 next.2 ∧
        InterfaceSafety.Domain (OpeningRound.get decks) next.2 ⦄) ∧
      (Game.check_invariants r.1 ⦃ result => result = .Ok () ⦄) ⦄ := by
  step with WP.spec_and (Composition.initial_refines seed decks legacy)
    (WP.spec_and (ActivatedInvariant.initialized seed decks legacy)
      (WP.spec_and (ActivatedHealthyHistory.initialized_health seed decks) (ActivatedDiagnosticHistory.initialized_health seed decks)))
    as ⟨initial,initialSpec,domain,physical,healthy,bounds⟩
  step with WP.spec_and (Composition.history_refines domain past)
    (WP.spec_and (ActivatedCoreHistory.history (OpeningRound.get decks) initial domain physical past)
      (WP.spec_and (ActivatedHealthyHistory.history (OpeningRound.get decks) initial domain healthy past)
        (ActivatedDiagnosticHistory.history (OpeningRound.get decks) initial domain bounds past)))
    as ⟨g,history,domain,_,physical,_,healthy,_,bounds⟩
  step with Composition.observation_refines domain viewer as ⟨observation,specified⟩
  exact ⟨⟨initial,initialSpec,history⟩,domain,specified,ActivatedGlobalMenu.total _ _ domain,
    Composition.step_refines domain,Diagnostics.game_checked ⟨physical,healthy,bounds⟩⟩

#print axioms checked
end Ruleset
