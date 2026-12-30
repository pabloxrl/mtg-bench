import ActivatedAssignmentDomain

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedAllocationFrame

def allocated (g : Game) (i : Usize) (c : Combat) (xs : alloc.vec.Vec U16) (face : U16) : Game :=
  {g with combat := g.combat.set i {c with assigned := xs,assigned_player := face}}

theorem mapped {α : Type} (g : Game) (i : Usize) (c : Combat)
    (selected : g.combat.val[i.val]? = some c) (xs : alloc.vec.Vec U16) (face : U16)
    (f : Combat → α) (same : f {c with assigned := xs,assigned_player := face} = f c) :
    (allocated g i c xs face).combat.val.map f = g.combat.val.map f := by
  have hi := (List.getElem?_eq_some_iff.mp selected).1
  have eq := (List.getElem?_eq_some_iff.mp selected).2
  simp only [allocated,alloc.vec.Vec.set_val_eq,List.map_set,same]
  have entry : (g.combat.val.map f)[i.val]'(by simpa using hi) = f c := by simp [eq]
  rw [← entry]
  exact List.set_getElem_self _

theorem membership (g : Game) (valid : ActivatedCombatMembership.Valid g)
    (i : Usize) (c : Combat) (selected : g.combat.val[i.val]? = some c)
    (xs : alloc.vec.Vec U16) (face : U16) (length : xs.length = c.assigned.length) :
    ActivatedCombatMembership.Valid (allocated g i c xs face) := by
  have here := List.mem_of_getElem? selected
  have attackers := mapped g i c selected xs face (fun c => c.attacker.val) rfl
  have blockers := mapped g i c selected xs face (fun c => c.blockers.val.map UScalar.val) rfl
  constructor
  · simpa only [List.map_map,Function.comp_def,TwoDeck.combat,attackers] using valid.attackers
  · intro entry member
    obtain ⟨raw,hraw,rfl⟩ := List.mem_map.mp member
    simp only [allocated,alloc.vec.Vec.set_val_eq] at hraw
    rcases List.mem_or_eq_of_mem_set hraw with old | new
    · exact valid.attackerRefs (TwoDeck.combat raw) (List.mem_map.mpr ⟨raw,old,rfl⟩)
    · rw [new]
      exact valid.attackerRefs (TwoDeck.combat c) (List.mem_map.mpr ⟨c,here,rfl⟩)
  · have eq := congrArg List.flatten blockers
    simp only [List.flatMap_map,List.flatMap,List.map_map,Function.comp_def,TwoDeck.combat] at eq ⊢
    rw [eq]
    simpa only [List.flatMap,List.map_map,Function.comp_def,TwoDeck.combat] using valid.blockers
  · intro entry member id present
    obtain ⟨raw,hraw,rfl⟩ := List.mem_map.mp member
    simp only [allocated,alloc.vec.Vec.set_val_eq] at hraw
    rcases List.mem_or_eq_of_mem_set hraw with old | new
    · exact valid.blockerRefs (TwoDeck.combat raw) (List.mem_map.mpr ⟨raw,old,rfl⟩) id present
    · rw [new] at present
      exact valid.blockerRefs (TwoDeck.combat c) (List.mem_map.mpr ⟨c,here,rfl⟩) id present
  · intro entry member
    obtain ⟨raw,hraw,rfl⟩ := List.mem_map.mp member
    simp only [allocated,alloc.vec.Vec.set_val_eq] at hraw
    rcases List.mem_or_eq_of_mem_set hraw with old | new
    · exact valid.lengths (TwoDeck.combat raw) (List.mem_map.mpr ⟨raw,old,rfl⟩)
    · rw [new]
      have previous := valid.lengths (TwoDeck.combat c) (List.mem_map.mpr ⟨c,here,rfl⟩)
      simp only [TwoDeck.combat,List.length_map] at previous ⊢
      change xs.val.length = c.assigned.val.length at length
      omega
  · intro entry member nonempty
    obtain ⟨raw,hraw,rfl⟩ := List.mem_map.mp member
    simp only [allocated,alloc.vec.Vec.set_val_eq] at hraw
    rcases List.mem_or_eq_of_mem_set hraw with old | new
    · exact valid.history (TwoDeck.combat raw) (List.mem_map.mpr ⟨raw,old,rfl⟩) nonempty
    · rw [new] at nonempty ⊢
      exact valid.history (TwoDeck.combat c) (List.mem_map.mpr ⟨c,here,rfl⟩) nonempty

theorem preserves (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTightPriority.Domain decks g) (i : Usize) (c : Combat)
    (selected : g.combat.val[i.val]? = some c) (xs : alloc.vec.Vec U16) (face : U16)
    (length : xs.length = c.assigned.length) :
    ActivatedTightPriority.Domain decks (allocated g i c xs face) := by
  have combat := membership g domain.live.combat.combat i c selected xs face length
  have geometry : ActivatedGeometry.Bounded (allocated g i c xs face) := by
    constructor
    · simpa only [allocated,alloc.vec.Vec.length,alloc.vec.Vec.set_val_eq,List.length_set] using domain.live.combat.turn.state.geometry.combat
    · intro entry member
      simp only [allocated,alloc.vec.Vec.set_val_eq] at member
      rcases List.mem_or_eq_of_mem_set member with old | new
      · exact domain.live.combat.turn.state.geometry.blockers entry old
      · rw [new]
        exact domain.live.combat.turn.state.geometry.blockers c (List.mem_of_getElem? selected)
  have core := domain.live.combat.turn.state.core
  refine ⟨⟨⟨⟨⟨?_,geometry⟩,domain.live.combat.turn.clock⟩,combat⟩,domain.live.life⟩,domain.tight⟩
  exact ⟨⟨core.structural.inventory,⟨core.structural.identities.below,core.structural.identities.unique⟩,
    core.structural.allocation,core.structural.payload,⟨core.structural.protocol.active,core.structural.protocol.owner⟩,core.structural.triggers_empty,core.structural.legacy⟩,
    core.bounds,core.potential,⟨core.resource.nonnegative,core.resource.power,core.resource.toughness⟩,core.plain⟩

theorem allocations_after (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTightPriority.Domain decks g) (live : g.outcome = none)
    (allocations : ActivatedResolverDomain.Allocations g) (i : Usize) (c : Combat)
    (selected : g.combat.val[i.val]? = some c) (xs : alloc.vec.Vec U16) (face : U16)
    (length : xs.length = c.assigned.length)
    (sum : face.val + CombatAllocation.total xs.val ≤ CombatPending.attackPower g c.attacker) :
    ActivatedResolverDomain.Allocations (allocated g i c xs face) := by
  have pending := ActivatedPendingDomain.pending decks g domain live allocations
  obtain ⟨p,hp,id,card,_⟩ := pending.attackers c (List.mem_of_getElem? selected)
  have lookup := CombatPending.power_lookup_domain pending p hp
  have basic := ActivatedCombatArithmetic.accumulation decks g domain.live
  have bound := basic.powerBudget g.active p hp
  have facts := AdvancedPending.power_facts p.card card
  have power : CombatPending.attackPower g c.attacker ≤ 23 := by
    rw [← id,lookup]
    simp [TwoDeck.combatPower,TwoDeck.permanent,basic.physical g.active p hp,basic.counters g.active p hp]
    rw [facts] at bound
    omega
  have source : face.val + CombatAllocation.total xs.val ≤ AdvancedBudget.potential g g.active c.attacker := by
    rw [← id,ActivatedPendingDomain.potential g domain.live.combat.turn.state.core.structural.identities
      g.active p hp (basic.physical g.active p hp) (basic.counters g.active p hp)]
    simpa only [← id,lookup] using sum
  have allocatedBounds := ActivatedAllocations.assigned g allocations i c xs face (sum.trans power) source
  exact allocatedBounds

theorem resolver (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTightPriority.Domain decks g) (live : g.outcome = none)
    (allocations : ActivatedResolverDomain.Allocations g) (i : Usize) (c : Combat)
    (selected : g.combat.val[i.val]? = some c) (xs : alloc.vec.Vec U16) (face : U16)
    (length : xs.length = c.assigned.length)
    (sum : face.val + CombatAllocation.total xs.val ≤ CombatPending.attackPower g c.attacker) :
    AdvancedResolve.Domain (allocated g i c xs face) := by
  exact ActivatedResolverDomain.resolve decks (allocated g i c xs face)
    (preserves decks g domain i c selected xs face length) live
    (allocations_after decks g domain live allocations i c selected xs face length sum)

#print axioms resolver
#print axioms preserves
#print axioms mapped
#print axioms membership
end ActivatedAllocationFrame
