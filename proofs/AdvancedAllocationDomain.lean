import AdvancedGameDomain
import CombatAssignMenu

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedAllocationDomain
open AdvancedAdvance CombatAllocation AdvancedSurvivors

abbrev allocate (g : Game) (i : Usize) (c : Combat) (xs : alloc.vec.Vec U16) (face : U16) : Game :=
  {g with combat := g.combat.set i {c with assigned := xs,assigned_player := face}}

theorem blocker_counts (g : Game) (i : Usize) (c : Combat)
    (hc : g.combat.val[i.val]? = some c) (xs : alloc.vec.Vec U16) (face : U16) :
    ((allocate g i c xs face).combat.val.map (fun d => d.blockers.length)) =
      (g.combat.val.map (fun d => d.blockers.length)) := by
  have hi := (List.getElem?_eq_some_iff.mp hc).1
  have he := (List.getElem?_eq_some_iff.mp hc).2
  simp only [allocate,alloc.vec.Vec.set_val_eq,List.map_set]
  have hm : (g.combat.val.map (fun d => d.blockers.length))[i.val]'(by simpa using hi) = c.blockers.length := by
    simp [he]
  rw [← hm]
  exact List.set_getElem_self _

theorem map_allocate {α : Type} (g : Game) (i : Usize) (c : Combat)
    (hc : g.combat.val[i.val]? = some c) (xs : alloc.vec.Vec U16) (face : U16)
    (f : Combat → α) (same : f {c with assigned := xs,assigned_player := face} = f c) :
    (allocate g i c xs face).combat.val.map f = g.combat.val.map f := by
  have hi := (List.getElem?_eq_some_iff.mp hc).1
  have he := (List.getElem?_eq_some_iff.mp hc).2
  simp only [allocate,alloc.vec.Vec.set_val_eq,List.map_set,same]
  have hm : (g.combat.val.map f)[i.val]'(by simpa using hi) = f c := by simp [he]
  rw [← hm]
  exact List.set_getElem_self _

/-- A legal point assignment preserves the checked advancement domain,
    including the actual attacker's effective power and distinct participants. -/
theorem domain {g : Game} (h : Domain g) (i : Usize) (c : Combat)
    (hc : g.combat.val[i.val]? = some c) (xs : alloc.vec.Vec U16) (face : U16)
    (hlen : xs.length = c.assigned.length) (htotal : face.val + total xs.val ≤ 23)
    (source : face.val + total xs.val ≤ AdvancedBudget.potential g g.active c.attacker) :
    Domain (allocate g i c xs face) := by
  have hcm := List.mem_of_getElem? hc
  refine ⟨⟨⟨h.boards,h.unique,h.cards,h.powerBudget,h.ids,h.physical,h.counters⟩,h.toughnessBudget,
    h.graves,h.life,h.marked_bound,?_,?_,?_,?_,h.powers,?_⟩,
    h.life_clock,h.turn_min,h.turn_max,h.phase,h.snapshot,h.capacity,h.effective_toughness,?_,?_,?_⟩
  · simpa [alloc.vec.Vec.length,alloc.vec.Vec.set_val_eq] using h.combat_bound
  · intro d hd
    simp only [alloc.vec.Vec.set_val_eq] at hd
    rcases List.mem_or_eq_of_mem_set hd with hd | rfl
    · exact h.entries d hd
    · have he := h.entries c hcm
      refine ⟨he.1,hlen.trans he.2.1,by change face.val ≤ 23; omega,?_⟩
      intro n hn
      change n < xs.val.length at hn
      change xs.val[n].val ≤ 23
      have hm : xs.val[n].val ∈ xs.val.map UScalar.val := List.mem_map.mpr ⟨_,List.getElem_mem hn,rfl⟩
      have hb : xs.val[n].val ≤ total xs.val := List.single_le_sum (by intros; omega) _ hm
      omega
  · rw [map_allocate g i c hc xs face Combat.attacker rfl]
    exact h.attackers
  · have same := congrArg List.flatten (map_allocate g i c hc xs face (fun c => c.blockers.val) rfl)
    simp only [AdvancedBudget.blockerIds,List.take_length,List.flatMap]
    rw [same]
    simpa only [AdvancedBudget.blockerIds,List.take_length,List.flatMap] using h.blockers
  · intro d hd
    simp only [alloc.vec.Vec.set_val_eq] at hd
    rcases List.mem_or_eq_of_mem_set hd with hd | rfl
    · exact h.assignedPower d hd
    · exact ⟨hlen.trans (h.entries c hcm).2.1,source⟩
  · intro player p hp hl d hd
    simp only [alloc.vec.Vec.set_val_eq] at hd
    rcases List.mem_or_eq_of_mem_set hd with hd | rfl
    · exact h.lands_outside player p hp hl d hd
    · exact h.lands_outside player p hp hl c hcm
  · unfold AdvancedBudget.blockersCount
    rw [List.take_length,blocker_counts g i c hc xs face]
    simpa [AdvancedBudget.blockersCount] using h.blockers_count
  · intro d hd
    simp only [alloc.vec.Vec.set_val_eq] at hd
    rcases List.mem_or_eq_of_mem_set hd with hd | rfl
    · exact h.allocations d hd
    · exact htotal

theorem entries_allocate (post : Game) (cs : List Combat) (i : Nat) (c : Combat)
    (hc : cs[i]? = some c) (xs : alloc.vec.Vec U16) (face : U16) :
    entries post (cs.set i {c with assigned := xs,assigned_player := face}) = entries post cs := by
  induction cs generalizing i with
  | nil => simp at hc
  | cons a cs ih =>
    cases i with
    | zero =>
      have he : a = c := by simpa using hc
      subst c
      cases hl : live post post.active a.attacker <;> simp [entries,entry,TwoDeck.combat,hl]
    | succ i =>
      have ht : cs[i]? = some c := by simpa using hc
      have he := ih i ht
      cases hl : live post post.active a.attacker
      · simpa [entries,hl] using he
      · simpa [entries,hl] using congrArg (List.cons (entry post a)) he

def Basis (g r : Game) : Prop := ∀ post, entries post r.combat.val = entries post g.combat.val

theorem allocation_basis (g : Game) (i : Usize) (c : Combat)
    (hc : g.combat.val[i.val]? = some c) (xs : alloc.vec.Vec U16) (face : U16) :
    Basis g (allocate g i c xs face) := by
  intro post
  simp only [allocate,alloc.vec.Vec.set_val_eq]
  exact entries_allocate post g.combat.val i.val c hc xs face

end AdvancedAllocationDomain
