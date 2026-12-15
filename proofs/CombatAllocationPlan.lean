import AdvancedAllocationTargets

open Aeneas Aeneas.Std mtg_engine
namespace CombatAllocationPlan

/-- Allocation targets include a player column as well as unordered blocker
    columns. Each damage step uses its own surviving-participant matrix. -/
abbrev Target := AdvancedAllocationTargets.Target
abbrev targetList := AdvancedAllocationTargets.amounts
abbrev targetFace := AdvancedAllocationTargets.face
abbrev Fits := AdvancedAllocationTargets.Fits
abbrev Full := AdvancedAllocationTargets.Full
abbrev assigned := AdvancedAllocationTargets.assigned

export AdvancedAllocationTargets (sum_le equal_of_sum deficit sum_map_bound assigned_bound full_when_none)

end CombatAllocationPlan
