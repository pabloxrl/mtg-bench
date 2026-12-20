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
  apply WP.spec_mono (Composition.initialized_observation seed decks past viewer)
  rintro r ⟨history,domain,observation⟩
  exact ⟨history,domain,observation,InterfaceMenu.total domain.state.toInv,
    Composition.step_refines domain,Diagnostics.game_checked domain⟩

end Ruleset
