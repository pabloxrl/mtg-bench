import AdvancedAllocationContext

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedAllocationAudit
open AdvancedAllocationTargets AdvancedAllocationDomain AdvancedAllocationLegality AdvancedAllocationContext CombatAllocation

def action (attacker : U8) : Option U8 → Action
  | none => .AssignPlayer attacker
  | some blocker => .Assign attacker blocker

theorem source_pending {decks g actions attacker target c}
    (h : ActivatedGlobal.Live decks g) (hm : CombatAssignMenu.Menu g actions)
    (ha : action attacker target ∈ actions) (hc : c ∈ g.combat.val) (hatt : c.attacker = attacker) :
    CombatPending.Pending g c := by
  rcases hm with ⟨_,rfl⟩ | ⟨i,d,hn,hd,rfl⟩
  · cases target <;> simp [action] at ha
  · have hda : d.attacker = attacker := by
      cases target with
      | none => exact (CombatAssignMenu.player_mem g d attacker).mp ha |>.1
      | some b => exact (CombatAssignMenu.assign_mem g d attacker b).mp ha |>.1
    have hcd := ActivatedAssignmentDomain.unique g h.state.live.combat.combat c d hc (List.mem_of_getElem? hd) (hatt.trans hda.symm)
    obtain ⟨_,d',hd',hpend,_⟩ := hn
    have he : d = d' := Option.some.inj (hd.symm.trans hd')
    simpa [hcd,he] using hpend

theorem set_mono (xs : List U16) (k : Nat) (v : U16) (hk : k < xs.length)
    (hv : xs[k]!.val ≤ v.val) :
    List.Forall₂ (· ≤ ·) (xs.map UScalar.val) ((xs.set k v).map UScalar.val) := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero =>
      exact .cons (by simpa using hv) (AdvancedAllocationMatrix.forall₂_refl _)
    | succ k =>
      exact .cons (Nat.le_refl _) (ih k (by simpa using hk) (by simpa using hv))

/-- A real point allocation has a checked pre-resolution matrix. Every target
    fitting that matrix also fits the prior partial allocation. -/
def Audit (decks : Fin 2 → cards.Deck) (g r : Game) : Prop := ∃ mid,
  MatrixDomain mid ∧ snapshot mid = snapshot g ∧
  (∀ t, Fits mid t → Fits g t) ∧ PlayerSafe mid ∧
  mid.priority_point = g.priority_point ∧ mid.phase = g.phase ∧ mid.outcome = g.outcome ∧ AdvancedAdvance.Transition mid r

theorem effect {decks g r actions attacker target}
    (h : ActivatedGlobal.Live decks g) (hp : g.phase = .Damage) (point : g.priority_point = none) (ho : g.outcome = none)
    (hs : PlayerSafe g) (hm : CombatAssignMenu.Menu g actions)
    (ha : action attacker target ∈ actions)
    (he : Composition.Effect g (action attacker target) r) : Audit decks g r := by
  cases target with
  | some blocker =>
    obtain ⟨i,k,c,v,hc,hatt,hblock,hk,hv,had⟩ := he
    have hcm := List.mem_of_getElem? hc
    have hpend := source_pending h hm ha hcm hatt
    have hne : Needs g c := ⟨hpend.1,hpend.2.2⟩
    have hinc : total (c.assigned.set k v).val = total c.assigned.val + 1 := by
      rw [alloc.vec.Vec.set_val_eq]
      exact CombatIncrement.total_increment c.assigned.val k.val v hk
        (by simpa [getElem!_pos c.assigned.val k.val hk] using hv)
    have hsum : c.assigned_player.val + total (c.assigned.set k v).val ≤ CombatPending.attackPower g c.attacker := by
      have hb := hpend.2.1
      rw [hinc]
      omega
    have hlen : (c.assigned.set k v).length = c.assigned.length := by
      simp [alloc.vec.Vec.length,alloc.vec.Vec.set_val_eq]
    have hmono : List.Forall₂ (· ≤ ·) (c.assigned.val.map UScalar.val)
        ((c.assigned.set k v).val.map UScalar.val) := by
      rw [alloc.vec.Vec.set_val_eq]
      exact set_mono c.assigned.val k.val v hk (by omega)
    refine ⟨allocate g i c (c.assigned.set k v) c.assigned_player,
      allocated_matrix h hp point ho i c hc _ _ hlen hsum,snapshot_update g i c hc _ _,?_,?_,rfl,rfl,rfl,had⟩
    · intro t ht
      exact AdvancedAllocationMatrix.fits_backward i c hc hne _ _ hmono (Nat.le_refl _) ht
    · exact blocker_update hs i c hcm _ (point_mono c.assigned k v hk (by omega))
  | none =>
    obtain ⟨i,c,v,hc,hatt,hpermit,hv,had⟩ := he
    have hcm := List.mem_of_getElem? hc
    have hpend := source_pending h hm ha hcm hatt
    have hne : Needs g c := ⟨hpend.1,hpend.2.2⟩
    have hsum : v.val + total c.assigned.val ≤ CombatPending.attackPower g c.attacker := by
      have hb := hpend.2.1
      omega
    refine ⟨allocate g i c c.assigned v,allocated_matrix h hp point ho i c hc _ _ rfl hsum,
      snapshot_update g i c hc _ _,?_,player_update hs i c v hpermit,rfl,rfl,rfl,had⟩
    intro t ht
    exact AdvancedAllocationMatrix.fits_backward i c hc hne _ _
      (AdvancedAllocationMatrix.forall₂_refl _) (by omega) ht

end AdvancedAllocationAudit
