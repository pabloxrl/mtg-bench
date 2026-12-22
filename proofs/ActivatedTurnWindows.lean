import ActivatedSimpleWindows
import ActivatedSimpleClock
import ActivatedUpkeepClock
import ActivatedEndStep

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedTurnWindows

@[step] theorem simple (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTurnDomain.Domain decks g) (live : g.outcome = none)
    (priority : InteractionInvariant.HasPriority g) (member : Action.Pass ∈ SpellLegalMenu.menu g)
    (passed : g.priority.passed = true) (empty : g.stack.val = [])
    (window : g.priority_point = some .Draw ∨ g.priority_point = some .BeginningCombat ∨
      g.priority_point = some .AfterDamage ∨ g.priority_point = some .EndCombat) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedTurnDomain.Domain decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (ActivatedWindowFrames.advances decks g domain.state live priority member passed empty window)
    (ActivatedWindowClock.passes decks g domain.state domain.clock live priority member passed empty window))
  exact fun _ h => ⟨h.1.1,h.1.2,h.2.2⟩

@[step] theorem main (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTurnDomain.Domain decks g) (live : g.outcome = none)
    (phase : g.phase = .Main1 ∨ g.phase = .Main2) (point : g.priority_point = none)
    (member : Action.Pass ∈ SpellLegalMenu.menu g)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedTurnDomain.Domain decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (ActivatedSimpleWindows.main decks g domain.state live phase point member passed empty)
    (ActivatedSimpleClock.main decks g domain.state domain.clock live phase point member passed empty))
  exact fun _ h => ⟨h.1.1,h.1.2,h.2.2⟩

@[step] theorem attackers (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTurnDomain.Domain decks g) (live : g.outcome = none)
    (point : g.priority_point = some .AfterAttackers)
    (member : Action.Pass ∈ SpellLegalMenu.menu g)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedTurnDomain.Domain decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (ActivatedSimpleWindows.attackers decks g domain.state live point member passed empty)
    (ActivatedSimpleClock.attackers decks g domain.state domain.clock live point member passed empty))
  exact fun _ h => ⟨h.1.1,h.1.2,h.2.2⟩

@[step] theorem upkeep (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTurnDomain.Domain decks g) (live : g.outcome = none)
    (phase : g.phase = .Main1) (point : g.priority_point = some .Upkeep)
    (member : Action.Pass ∈ SpellLegalMenu.menu g)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedTurnDomain.Domain decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (ActivatedUpkeep.passes decks g domain.state live phase point member passed empty)
    (ActivatedUpkeepClock.passes decks g domain.state domain.clock live phase point member passed empty))
  exact fun _ h => ⟨h.1.1,h.1.2,h.2.2⟩

@[step] theorem end_step (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTurnDomain.Domain decks g) (live : g.outcome = none)
    (point : g.priority_point = some .EndStep)
    (member : Action.Pass ∈ SpellLegalMenu.menu g)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedTurnDomain.Domain decks r.2 ⦄ := by
  apply WP.spec_mono (ActivatedEndStep.passes decks g domain.state domain.clock live point member passed empty)
  exact fun _ h => ⟨h.1,h.2.1,h.2.2⟩

#print axioms simple
#print axioms main
#print axioms attackers
#print axioms upkeep
#print axioms end_step
end ActivatedTurnWindows
