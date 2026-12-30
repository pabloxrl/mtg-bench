import TriggerPlacement

open Aeneas Aeneas.Std mtg_engine

namespace TriggerCapture

/-- Capturing appends one distinct entry and records active-player placement
order. Repeated equal entries are retained. The capacity premise must be
established by each admitted composition. -/
@[step] theorem append (batch : triggers.Batch) (active : Player)
    (entry : triggers.Captured) (room : batch.pending.length < Usize.max) :
    triggers.Batch.capture batch active entry ⦃ next =>
      next.active = active ∧ next.pending.val = batch.pending.val ++ [entry] ⦄ := by
  unfold triggers.Batch.capture
  step
  simp_all

/-- Definitions without a triggered ability cannot manufacture captured events. -/
theorem absent (g : Game) (controller : Player) (object : U8) (card : cards.Card)
    (event : triggers.EventKind) (facts : cards.Facts)
    (lookup : cards.Card.facts card = .ok facts)
    (absent : ∀ ability, facts.ability ≠ .Triggered ability) :
    triggers.Game.capture_trigger g controller object card event = .ok g := by
  unfold triggers.Game.capture_trigger
  rw [lookup]
  simp only [bind_ok]
  cases ability : facts.ability <;> simp only [ability]
  case Triggered trigger => exact False.elim (absent trigger ability)

/-- An unrelated self-event is ignored; the source, ownership and existing
batch remain unchanged. -/
theorem different_event (g : Game) (controller : Player) (object : U8) (card : cards.Card)
    (event : triggers.EventKind) (facts : cards.Facts) (ability : triggers.Ability)
    (lookup : cards.Card.facts card = .ok facts)
    (trigger : facts.ability = .Triggered ability) (different : ability.event ≠ event) :
    triggers.Game.capture_trigger g controller object card event = .ok g := by
  unfold triggers.Game.capture_trigger
  rw [lookup]
  simp only [bind_ok, trigger]
  cases source : ability.event <;> cases event <;>
    simp_all [triggers.EventKind.Insts.CoreCmpPartialEqEventKind.eq,
      triggers.EventKind.read_discriminant]

/-- Matching self-events capture the controller and source identity at event
time, independent of later battlefield lookup. Existing entries are retained. -/
theorem matching_event (g : Game) (controller : Player) (object : U8) (card : cards.Card)
    (event : triggers.EventKind) (facts : cards.Facts) (ability : triggers.Ability)
    (lookup : cards.Card.facts card = .ok facts)
    (trigger : facts.ability = .Triggered ability) (matching : ability.event = event)
    (room : g.triggers.pending.length < Usize.max) :
    triggers.Game.capture_trigger g controller object card event ⦃ next =>
      ∃ batch, next = {g with triggers := batch} ∧ batch.active = g.active ∧
        batch.pending.val = g.triggers.pending.val ++
          [⟨⟨object, card, controller⟩, event, ability.program⟩] ⦄ := by
  have same : triggers.EventKind.Insts.CoreCmpPartialEqEventKind.eq event event = .ok true := by
    cases event <;> simp [triggers.EventKind.Insts.CoreCmpPartialEqEventKind.eq,
      triggers.EventKind.read_discriminant]
  unfold triggers.Game.capture_trigger
  rw [lookup]
  simp only [bind_ok, trigger, matching, same, ↓reduceIte]
  step with append g.triggers g.active
    ⟨⟨object, card, controller⟩, event, ability.program⟩ room as ⟨batch, active, entries⟩
  exact ⟨batch, rfl, active, entries⟩

end TriggerCapture
