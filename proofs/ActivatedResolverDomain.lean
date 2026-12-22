import ActivatedTightMixed

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedResolverDomain

/-- Allocation totals are the remaining combat-local condition. All board,
    resource, life and participant bounds follow from the initialized domain. -/
def Allocations (g : Game) : Prop := ∀ c ∈ g.combat.val,
  c.assigned_player.val + CombatAllocation.total c.assigned.val ≤ 23 ∧
  c.assigned_player.val + CombatAllocation.total c.assigned.val ≤ AdvancedBudget.potential g g.active c.attacker

theorem resolve (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTightPriority.Domain decks g) (live : g.outcome = none)
    (allocations : Allocations g) : AdvancedResolve.Domain g := by
  have combat := domain.live.combat.combat
  refine ⟨ActivatedCombatArithmetic.accumulation decks g domain.live,
    ActivatedCombatArithmetic.toughness decks g domain.live,
    ActivatedCombatArithmetic.graveyards decks g domain.live,
    ActivatedDeclarationWindows.life_bound decks g domain.live live,
    ActivatedTightDamage.resolver_bound g domain.tight,
    ActivatedCombatCapacity.attackers decks g domain.live.combat.turn.state.core.structural.inventory combat,
    ?_,ActivatedCombatTotals.attackers g combat,ActivatedCombatTotals.blockers g combat,
    ActivatedCombatTotals.power decks g domain.live,?_⟩
  · intro c member
    have bound := (allocations c member).1
    have length := combat.lengths (TwoDeck.combat c) (List.mem_map.mpr ⟨c,member,rfl⟩)
    simp only [TwoDeck.combat,List.length_map] at length
    refine ⟨domain.live.combat.turn.state.geometry.blockers c member,length,by omega,?_⟩
    intro n hn
    have value : (c.assigned.val[n]'hn).val ≤ CombatAllocation.total c.assigned.val := by
      apply List.single_le_sum (fun x _ => Nat.zero_le x)
      exact List.mem_map.mpr ⟨c.assigned.val[n],List.getElem_mem hn,rfl⟩
    omega
  · intro c member
    have length := combat.lengths (TwoDeck.combat c) (List.mem_map.mpr ⟨c,member,rfl⟩)
    simp only [TwoDeck.combat,List.length_map] at length
    exact ⟨length,(allocations c member).2⟩

#print axioms resolve
end ActivatedResolverDomain
