import SharedCombatSurvival
import ActivatedAllocations

open Aeneas Aeneas.Std mtg_engine
namespace SharedAllocations

 def Valid (g : Game) : Prop := ∀ c ∈ g.combat.val,
    c.assigned.length = c.blockers.length ∧ c.assigned_player.val + CombatAllocation.total c.assigned.val ≤
      SharedCombatBudget.potential g g.active c.attacker

 theorem zero (g : Game) (combat : SharedCombatMembership.Valid g) (zero : ActivatedAllocations.Zero g) : Valid g := by
  intro c member
  have mapped : TwoDeck.combat c ∈ g.combat.val.map TwoDeck.combat := List.mem_map.mpr ⟨c,member,rfl⟩
  have length := combat.lengths (TwoDeck.combat c) mapped
  have z := zero (TwoDeck.combat c) mapped
  simp only [TwoDeck.combat,List.length_map] at length z
  refine ⟨length,?_⟩
  simp [CombatAllocation.total,z.1,z.2]

 theorem advanced (g r : Game) (before : Valid g) (combat : SharedCombatMembership.Valid r)
    (snapshot : g.first_damage_step = true → g.early_participants.val ≠ [])
    (transition : SharedCombatAdvance.Transition g r) :
    Valid r ∧ (r.first_damage_step = true → r.early_participants.val ≠ []) := by
  cases transition with
  | pending i next => exact ⟨before,snapshot⟩
  | terminal resolved next effect over =>
    exact ⟨zero _ combat (ActivatedAllocations.empty _ rfl),by simp [SharedCombatAdvance.finished]⟩
  | normal resolved pruned next effect live normal frame shape =>
    have z := ActivatedAllocations.pruned (SharedCombatClock.nextStep resolved) pruned resolved.combat.val shape
    refine ⟨zero _ combat z,?_⟩
    rw [frame]
    simp [SharedCombatAdvance.opened,SharedCombatClock.nextStep]
  | early resolved pruned next effect live first frame shape =>
    have z := ActivatedAllocations.pruned (SharedCombatClock.nextStep resolved) pruned resolved.combat.val shape
    refine ⟨zero _ combat z,?_⟩
    rw [frame]
    simp [SharedCombatAdvance.opened,SharedCombatClock.nextStep]

#print axioms zero
#print axioms advanced
end SharedAllocations
