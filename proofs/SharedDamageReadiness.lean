import SharedCombatGeometry
import SharedExactCombatReadiness
import SharedTurnCore

open Aeneas Aeneas.Std mtg_engine
namespace SharedDamageReadiness

theorem attackers (g : Game) (combat : SharedCombatMembership.Valid g) :
    (g.combat.val.map Combat.attacker).Nodup := by
  have mapped : (g.combat.val.map Combat.attacker).map UScalar.val =
      (g.combat.val.map TwoDeck.combat).map TwoDeck.Combat.attacker := by
    simp [List.map_map,Function.comp_def,TwoDeck.combat]
  exact List.Nodup.of_map UScalar.val (mapped ▸ combat.attackers)

theorem blockers (g : Game) (combat : SharedCombatMembership.Valid g) :
    (SharedCombatBudget.blockerIds g g.combat.length).Nodup := by
  have mapped : (SharedCombatBudget.blockerIds g g.combat.length).map UScalar.val =
      (g.combat.val.map TwoDeck.combat).flatMap TwoDeck.Combat.blockers := by
    simp [SharedCombatBudget.blockerIds,alloc.vec.Vec.length,List.map_flatMap,List.flatMap_map,
      Function.comp_def,TwoDeck.combat]
  exact List.Nodup.of_map UScalar.val (mapped ▸ combat.blockers)

theorem ready (decks : Player → cards.Deck) (g : Game)
    (core : SharedTurnCore.Core decks g) (combat : SharedCombatMembership.Valid g)
    (live : g.outcome = none) (positive : 1 ≤ g.turn.val) (point : g.priority_point = none)
    (assigned : ∀ c ∈ g.combat.val, c.assigned.length = c.blockers.length ∧
      c.assigned_player.val + CombatAllocation.total c.assigned.val ≤
        SharedCombatBudget.potential g g.active c.attacker) : SharedCombatResolve.Domain g := by
  have geometry := SharedCombatGeometry.bound g core.resources.1 (by have := core.recipe.1; omega) combat
  have basic := SharedCombatDomain.blockers decks g core.toRecipe
  have maximum (id : U8) : SharedCombatBudget.potential g g.active id ≤ 41 := by
    unfold SharedCombatBudget.potential SpellCombatLookupBudget.potential
    cases found : (AdvancedSurvivors.board g g.active).val.find? (fun p => p.id == id) with
    | none => simp [found]
    | some p => simpa [found,SharedCombatBudget.effectivePower] using basic.powerMax g.active p (List.mem_of_find?_eq_some found)
  apply SharedExactCombatReadiness.ready decks g core.toRecipe core.clock core.drawClock live positive point
    core.stable core.lands geometry.combat _ (attackers g combat) (blockers g combat) assigned
  intro c hc
  have bound := (assigned c hc).2.trans (maximum c.attacker)
  refine ⟨geometry.blockers c hc,(assigned c hc).1,by omega,?_⟩
  intro n hn
  have part : c.assigned.val[n].val ≤ CombatAllocation.total c.assigned.val := by
    unfold CombatAllocation.total
    exact List.single_le_sum (by intros; omega) _ (List.mem_map.mpr ⟨c.assigned.val[n],List.getElem_mem _,rfl⟩)
  omega

#print axioms ready
end SharedDamageReadiness
