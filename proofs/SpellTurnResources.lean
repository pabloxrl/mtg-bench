import SpellResourceAllocation

open Aeneas Aeneas.Std mtg_engine
namespace SpellTurnResources
open SpellResource

/-- Drawing, discarding and changing priority retain the battlefield layers;
    putting an additional card in the graveyard only increases the credit. -/
theorem boards (g r : Game) (h : Budget g)
    (same : ∀ i : Fin 2, r.seats.val[i.val].board = g.seats.val[i.val].board)
    (grave : graveCredit g ≤ graveCredit r) : Budget r := by
  have objects : SpellResource.objects r = SpellResource.objects g := by
    have zero := same 0
    have one := same 1
    change r.seats.val[0].board = g.seats.val[0].board at zero
    change r.seats.val[1].board = g.seats.val[1].board at one
    simp only [SpellResource.objects,zero,one]
  refine ⟨?_,?_,?_⟩
  · simpa only [objects] using h.nonnegative
  · have bound := h.power
    simp only [SpellResource.power,objects]
    exact le_trans bound (by exact_mod_cast grave)
  · have bound := h.toughness
    simp only [SpellResource.toughness,objects]
    exact le_trans bound (by exact_mod_cast grave)

end SpellTurnResources
