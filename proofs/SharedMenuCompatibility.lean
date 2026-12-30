import SharedLegalMenu
import SpellLegalMenu

open Aeneas Aeneas.Std mtg_engine
namespace SharedMenuCompatibility

/-- The expanded domain changes capacity proofs, not ordinary choice semantics.
This equality is between menu specifications, not reuse of legacy reachability. -/
theorem ordinary (g : Game) : SharedLegalMenu.menu g = SpellLegalMenu.menu g := by
  rfl

#print axioms ordinary
end SharedMenuCompatibility
