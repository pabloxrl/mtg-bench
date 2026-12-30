import SharedCombatDeclarations

open Aeneas Aeneas.Std mtg_engine
namespace SharedCombatExtension

 theorem preserves (g r : Game) (before : SharedCombatMembership.Valid g)
    (objects : ∀ i : Fin 2, (g.seats.val[i.val].board.val.map SharedCombatContinuity.key).Sublist
      (r.seats.val[i.val].board.val.map SharedCombatContinuity.key))
    (active : r.active = g.active) (combat : r.combat = g.combat) : SharedCombatMembership.Valid r := by
  constructor
  · simpa only [combat] using before.attackers
  · intro c member
    rw [combat] at member
    rw [active]
    exact SharedCombatDeclarations.reference_extended g r g.active c.attacker objects (before.attackerRefs c member)
  · simpa only [combat] using before.blockers
  · intro c member id present
    rw [combat] at member
    rw [active]
    exact SharedCombatDeclarations.reference_extended g r (Foundation.other g.active) id objects (before.blockerRefs c member id present)
  · simpa only [combat] using before.lengths
  · simpa only [combat] using before.history

 theorem frame (g r : Game) (before : SharedCombatMembership.Valid g)
    (seats : r.seats = g.seats) (active : r.active = g.active) (combat : r.combat = g.combat) :
    SharedCombatMembership.Valid r :=
  preserves g r before (by intro i; rw [seats]) active combat

#print axioms preserves
end SharedCombatExtension
