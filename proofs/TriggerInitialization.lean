import Opening
import TriggerPlacement

open Aeneas Aeneas.Std mtg_engine

namespace TriggerInitialization

/-- The production constructor initializes placement bookkeeping for every seed
and existing deck pairing. No caller-supplied trigger condition is assumed. -/
theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g =>
      g.triggers.pending.val = [] ∧ g.triggers.active = g.active ⦄ := by
  unfold Game.new
  simp only [interaction.ManaPool.empty, interaction.PriorityWindow.new,
    triggers.Batch.new, bind_ok]
  step
  step
  step
  step
  simp [alloc.vec.Vec.new]

/-- Construction cannot introduce a trigger-placement decision before opening
choices. Preservation through game actions is a separate obligation. -/
theorem no_opening_trigger (seed : U64) (decks : Array cards.Deck 2#usize) :
    (do let g ← Game.new seed decks
        triggers.Batch.actor g.triggers) ⦃ actor => actor = none ⦄ := by
  step with initialized seed decks as ⟨g, empty, active⟩
  exact TriggerPlacement.empty_actor g.triggers empty

end TriggerInitialization
