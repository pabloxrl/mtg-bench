import SharedCombatMembership
import SharedTurnCore
import SharedCombatBudget

open Aeneas Aeneas.Std mtg_engine
namespace SharedAllocationFrame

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

theorem membership (g : Game) (valid : SharedCombatMembership.Valid g)
    (i : Usize) (c : Combat) (selected : g.combat.val[i.val]? = some c)
    (xs : alloc.vec.Vec U16) (face : U16) (length : xs.length = c.assigned.length) :
    SharedCombatMembership.Valid (allocated g i c xs face) := by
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

theorem core (decks : Player → cards.Deck) (g : Game)
    (before : SharedTurnCore.Core decks g) (i : Usize) (c : Combat)
    (xs : alloc.vec.Vec U16) (face : U16) :
    SharedTurnCore.Core decks (allocated g i c xs face) := by
  exact ⟨⟨⟨SharedExactFrame.preserves decks g _ before.toExact rfl rfl rfl rfl,before.spending⟩,
    ⟨before.protocol.active,before.protocol.pending,before.protocol.triggerActor,before.protocol.ordinary⟩,
    before.clock⟩,before.typed,before.drawClock⟩

 theorem allocations (g : Game)
    (before : ∀ c ∈ g.combat.val, c.assigned.length = c.blockers.length ∧
      c.assigned_player.val + CombatAllocation.total c.assigned.val ≤ SharedCombatBudget.potential g g.active c.attacker)
    (i : Usize) (c : Combat) (selected : g.combat.val[i.val]? = some c)
    (xs : alloc.vec.Vec U16) (face : U16) (length : xs.length = c.assigned.length)
    (bounded : face.val + CombatAllocation.total xs.val ≤ SharedCombatBudget.potential g g.active c.attacker) :
    ∀ d ∈ (allocated g i c xs face).combat.val, d.assigned.length = d.blockers.length ∧
      d.assigned_player.val + CombatAllocation.total d.assigned.val ≤
        SharedCombatBudget.potential (allocated g i c xs face) g.active d.attacker := by
  intro d member
  simp only [allocated,alloc.vec.Vec.set_val_eq] at member
  rcases List.mem_or_eq_of_mem_set member with old | rfl
  · exact before d old
  · exact ⟨length.trans (before c (List.mem_of_getElem? selected)).1,bounded⟩

#print axioms membership
#print axioms core
#print axioms allocations
end SharedAllocationFrame
