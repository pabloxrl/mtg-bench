import ActivatedPendingReplay
import AdvancedAllocationChoice

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedAllocationPlan
open ActivatedGlobal AdvancedAllocationTargets CombatAllocation AdvancedAllocationDomain

def State (decks : Fin 2 → cards.Deck) (g : Game) : Prop :=
  ActivatedGlobal.Inv decks g ∧ ActivatedPendingHistory.Valid g

theorem blockers_nodup (g : Game) (combat : ActivatedCombatMembership.Valid g)
    (c : Combat) (member : c ∈ g.combat.val) : c.blockers.val.Nodup := by
  have each := (List.nodup_flatMap.mp combat.blockers).1 (TwoDeck.combat c) (List.mem_map.mpr ⟨c,member,rfl⟩)
  exact List.Nodup.of_map UScalar.val each

theorem next_exists {decks g} (h : State decks g) (phase : g.phase = .Damage)
    (point : g.priority_point = none) (ho : g.outcome = none) :
    ∃ (i : Usize) (c : Combat), CombatPending.Next g (some i) ∧ g.combat.val[i.val]? = some c := by
  obtain ⟨i,next⟩ := h.2 phase point ho
  have domain := ActivatedPendingDomain.pending (playerDecks decks) g (h.1 ho).state ho (h.1 ho).allocations
  have next' := (CombatPending.next_equiv domain (some i)).mpr next
  exact ⟨i,next'.2.choose,next',next'.2.choose_spec.1⟩

theorem progress {decks g t r} (h : Live decks g) (ho : g.outcome = none) (ht : Fits g t)
    (i : Usize) (c : Combat) (hc : g.combat.val[i.val]? = some c) (hne : Needs g c)
    (xs : alloc.vec.Vec U16) (player : U16) (hlen : xs.length = c.assigned.length)
    (hx : List.Forall₂ (· ≤ ·) (xs.val.map UScalar.val) (amounts t c))
    (hf : player.val ≤ face t c)
    (hv : player.val + total xs.val = c.assigned_player.val + total c.assigned.val + 1)
    (he : AdvancedAdvance.Transition (allocate g i c xs player) r) : Progress g t r := by
  have hcm := List.mem_of_getElem? hc
  have hxs := sum_le hx
  have hp := ht.power c hcm hne
  have hs : player.val + total xs.val ≤ CombatPending.attackPower g c.attacker := by
    change player.val + (xs.val.map UScalar.val).sum ≤ _
    omega
  have max := ActivatedAdvanceDamage.allocation_bound (playerDecks decks) g h.state ho h.allocations c hcm _ hs
  have domain := ActivatedPendingDomain.pending (playerDecks decks) g h.state ho h.allocations
  exact ⟨allocate g i c xs player,ht.update i c hcm hne xs player hx hf,
    pending_domain_update domain i c hcm xs player hlen hs max,
    snapshot_update g i c hc xs player,assigned_update g i c hc xs player hv,rfl,rfl,he⟩

theorem assigned_bound {decks g} (h : Live decks g) (ho : g.outcome = none) : assigned g ≤ 200 := by
  have domain := ActivatedResolverDomain.resolve (playerDecks decks) g h.state ho h.allocations
  have sum_le (xs : List Combat)
      (bound : ∀ c ∈ xs, c.assigned_player.val + total c.assigned.val ≤ AdvancedBudget.potential g g.active c.attacker) :
      (xs.map (fun c => c.assigned_player.val + total c.assigned.val)).sum ≤
        (xs.map (fun c => AdvancedBudget.potential g g.active c.attacker)).sum := by
    induction xs with
    | nil => simp
    | cons c cs ih =>
      have head := bound c (by simp)
      have tail := ih (fun q hq => bound q (by simp [hq]))
      simp only [List.map_cons,List.sum_cons]
      omega
  have first := sum_le g.combat.val (fun c hc => (domain.assignedPower c hc).2)
  have second := SpellCombatLookupBudget.sum_bound (AdvancedSurvivors.board g g.active).val
    (g.combat.val.map Combat.attacker) AdvancedBudget.effectivePower domain.attackers
  have third := domain.powers g.active
  simp only [List.map_map,Function.comp_def] at second
  exact first.trans (second.trans third)

#print axioms next_exists
#print axioms progress
#print axioms assigned_bound
end ActivatedAllocationPlan
