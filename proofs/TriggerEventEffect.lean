import TriggerCapture
import Mana

open Aeneas Aeneas.Std mtg_engine
namespace TriggerEventEffect
noncomputable section

def same : triggers.EventKind → triggers.EventKind → Bool
  | .EntersBattlefield, .EntersBattlefield | .Dies, .Dies => true
  | _, _ => false

def emitted (card : cards.Card) (controller : Player) (object : U8)
    (event : triggers.EventKind) : List triggers.Captured :=
  match (Mana.facts card).ability with
  | .Triggered ability =>
    if same ability.event event then [⟨⟨object,card,controller⟩,event,ability.program⟩] else []
  | _ => []

/-- Capture preserves every field except the pending batch. Its exact append
records event-time controller, source object and program even if the source
subsequently disappears. Capacity remains an explicit composition obligation. -/
@[step] theorem capture (g : Game) (controller : Player) (object : U8)
    (card : cards.Card) (event : triggers.EventKind) (hc : card.val < 60)
    (room : g.triggers.pending.length < Usize.max) :
    triggers.Game.capture_trigger g controller object card event ⦃ next =>
      ∃ batch, next = {g with triggers := batch} ∧
        batch.pending.val = g.triggers.pending.val ++ emitted card controller object event ∧
        batch.active = if (emitted card controller object event).isEmpty then g.triggers.active else g.active ⦄ := by
  unfold triggers.Game.capture_trigger
  rw [Mana.expanded_facts_refines card hc]
  simp only [bind_ok]
  cases ability : (Mana.facts card).ability
  all_goals try (simp [ability, emitted, WP.spec_ok] <;> exact ⟨g.triggers,rfl,rfl,rfl⟩)
  case Triggered trigger =>
    cases source : trigger.event <;> cases event
    all_goals simp [triggers.EventKind.Insts.CoreCmpPartialEqEventKind.eq,
      triggers.EventKind.read_discriminant, source, bind_ok, ↓reduceIte]
    all_goals try (simp [emitted,ability,source,same,WP.spec_ok] <;> exact ⟨g.triggers,rfl,rfl,rfl⟩)
    all_goals
      step with TriggerCapture.append g.triggers g.active _ room as ⟨batch,active,entries⟩
      refine ⟨batch,rfl,?_,?_⟩ <;> simp_all [emitted,same]

#print axioms capture
end
end TriggerEventEffect
