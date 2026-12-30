import Mana
import TriggerCapture

open Aeneas Aeneas.Std mtg_engine

namespace TriggerCatalog

/-- The existing 52-definition registry has no trigger programs. This closed
catalog fact does not authorize future definitions or token compositions. -/
theorem absent (card : cards.Card) (bound : card.val < 52) :
    ∀ ability, (Mana.facts card).ability ≠ .Triggered ability := by
  have all : ∀ i : Fin 52, ∀ facts : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok facts →
      ∀ ability, facts.ability ≠ .Triggered ability := by
    intro i facts lookup
    fin_cases i <;> simp [cards.Card.facts, cards.CATALOG, Array.index_usize] at lookup <;>
      subst facts <;> simp
  exact all ⟨card.val, bound⟩ (Mana.facts card) (Mana.catalog_facts_refines card bound)

/-- Event capture is an exact stutter for every previously admitted definition,
including existing mixed activated/spell fixtures. -/
@[simp] theorem capture_unchanged (g : Game) (controller : Player) (object : U8)
    (card : cards.Card) (event : triggers.EventKind) (bound : card.val < 52) :
    triggers.Game.capture_trigger g controller object card event = .ok g :=
  TriggerCapture.absent g controller object card event (Mana.facts card)
    (Mana.catalog_facts_refines card bound) (absent card bound)

end TriggerCatalog
