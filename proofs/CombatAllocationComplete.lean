import CombatAllocationProgress
import CombatReach

open Aeneas Aeneas.Std mtg_engine

namespace CombatAllocationPlan
open CombatReach CombatInvariant CombatSnapshot CombatIncrement CombatAllocation

def Resolved (before : Game) (t : Target) (after : Game) : Prop :=
  ∃ full, snapshot full = snapshot before ∧ Full full t ∧ CombatResolution.Effect full after

/-- Construct an allocation history using actual exported Assign actions. Each
    choice goes to a blocker whose requested total has not yet been reached. -/
theorem complete_bounded {decks g t} (h : Inv decks g) (hp : g.phase = .Damage)
    (ho : g.outcome = none) (ht : Fits g t) (fuel : Nat) (hf : 201 - assigned g ≤ fuel) :
    Bounded Game.apply fuel g (fun r => Inv decks r ∧ Resolved g t r) := by
  induction fuel generalizing g with
  | zero =>
    have hb := assigned_bound (domain h)
    omega
  | succ fuel ih =>
    obtain ⟨index,c,k,hn,hic,hk,hdeficit⟩ := pick h hp ht
    have hc : c ∈ g.combat.val := List.mem_of_getElem? hic
    let blocker := c.blockers.val[k]!
    let actions := c.blockers.val.map (fun b => Action.Assign c.attacker b) ++ [.Concede]
    have hm : CombatAssignMenu.Menu g actions := Or.inr ⟨index,c,hn,hic,rfl⟩
    have hbmem : blocker ∈ c.blockers.val := by
      dsimp [blocker]
      rw [getElem!_pos c.blockers.val k hk]
      exact List.getElem_mem hk
    have ha : Action.Assign c.attacker blocker ∈ actions := by
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨blocker,hbmem,rfl⟩
    refine Or.inr ⟨.Assign c.attacker blocker,?_⟩
    apply WP.spec_mono (WP.spec_and (assign_valid h hp ho c.attacker blocker actions hm ha)
      (CombatAssign.assign h hp ho c.attacker blocker actions hm ha))
    rintro ⟨result,r⟩ ⟨⟨hok,hinv⟩,_,i,j,d,v,hid,hatt,hjb,hja,hv,hpower,he⟩
    have hdmem : d ∈ g.combat.val := List.mem_of_getElem? hid
    have hdc : d = c := combat_unique h d hdmem c hc hatt
    subst d
    have hj : j.val < c.blockers.val.length := (List.getElem?_eq_some_iff.mp hjb).1
    have hjk : j.val = k := by
      apply (blockers_nodup h c hc).getElem_inj_iff.mp
      simpa only [List.getElem?_eq_getElem hj,Option.some.injEq,blocker,
        getElem!_pos c.blockers.val k hk] using hjb
    have htarget : v.val ≤ (targetList t c)[j.val]'(by simpa [targetList] using hj) := by
      have hd' : c.assigned.val[j.val]!.val < t c.attacker c.blockers.val[j.val]! := by simpa [hjk] using hdeficit
      simp only [targetList,List.getElem_map]
      rw [getElem!_pos c.blockers.val j.val hj] at hd'
      omega
    have ht' := Fits.update ht i c hc j v (by simpa [targetList] using hj) htarget
    have htotal : total (c.assigned.set j v).val = total c.assigned.val + 1 := by
      rw [alloc.vec.Vec.set_val_eq]
      exact total_increment c.assigned.val j.val v hja (by simpa [getElem!_pos c.assigned.val j.val hja] using hv)
    have hsum : total (c.assigned.set j v).val ≤ CombatPending.attackPower g c.attacker := by
      rw [htotal]; omega
    have hmid := domain_update (domain h) i c hc (c.assigned.set j v)
      (by simp [alloc.vec.Vec.length,alloc.vec.Vec.set_val_eq]) hsum
    have hcount := assigned_update g i c hid j v hja hv
    have hsnap := snapshot_update g i c hid (c.assigned.set j v)
    refine ⟨hok,?_⟩
    rcases he with ⟨hnone,heffect⟩ | ⟨next,hnext,hr⟩
    · apply bounded_stop
      exact ⟨hinv,_,hsnap,full_when_none hmid ht' hnone,heffect⟩
    · dsimp only at hr
      subst r
      have hb := assigned_bound hmid
      have hnextfuel : 201 - assigned {g with combat := g.combat.set i {c with assigned := c.assigned.set j v}} ≤ fuel := by
        omega
      have hrec := ih hinv hp ho ht' hnextfuel
      apply bounded_mono hrec
      rintro after ⟨hv,full,hs,hfull,heffect⟩
      exact ⟨hv,full,hs.trans hsnap,hfull,heffect⟩

/-- Every legal target distribution is realized within the deck-derived bound;
    arbitrary overassignment is allowed because Fits mentions only sums and
    componentwise remaining amounts, never toughness or blocker order. -/
theorem complete {decks g t} (h : Inv decks g) (hp : g.phase = .Damage)
    (ho : g.outcome = none) (ht : Fits g t) :
    Bounded Game.apply 201 g (fun r => Inv decks r ∧ Resolved g t r) :=
  complete_bounded h hp ho ht 201 (by omega)

def LegalTarget (g : Game) (t : Target) : Prop := ∀ c ∈ g.combat.val,
  c.blockers.val ≠ [] → (targetList t c).sum = CombatPending.attackPower g c.attacker

theorem zero_fits (xs ys : List Nat) (hl : xs.length = ys.length) (hz : xs.sum = 0) :
    List.Forall₂ (· ≤ ·) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.sum_cons] at hz
      exact List.Forall₂.cons (by omega) (ih ys (by simpa using hl) (by omega))

theorem fits_block {decks g t} (h : Inv decks g) (hp : g.phase = .Block) (ht : LegalTarget g t) : Fits g t := by
  intro c hc
  have he := CombatState.entries h.valid (TwoDeck.combat c) (List.mem_map.mpr ⟨c,hc,rfl⟩)
  have hz := he.2.2.2.2.2 (by simp [TwoDeck.abstract,TwoDeck.phase,hp])
  refine ⟨zero_fits _ _ ?_ hz,ht c hc⟩
  simpa [TwoDeck.combat,targetList] using he.2.1

/-- From any completed block declaration, every full natural-number allocation
    whose per-attacker sum is its power is expressible by FinishBlocks and Assign.
    Empty blocks resolve immediately. No target is restricted by lethal damage. -/
theorem finish_complete {decks g t} (h : Inv decks g) (hp : g.phase = .Block)
    (ho : g.outcome = none) (ht : LegalTarget g t) :
    Bounded Game.apply 202 g (fun r => Inv decks r ∧ Resolved g t r) := by
  have hf := fits_block h hp ht
  refine Or.inr ⟨.FinishBlocks,?_⟩
  apply WP.spec_mono (WP.spec_and (finish_blocks_valid h hp ho) (CombatFinish.finish_blocks h hp ho))
  rintro ⟨result,r⟩ ⟨⟨hok,hinv⟩,_,he⟩
  refine ⟨hok,?_⟩
  rcases he with ⟨hn,he⟩ | ⟨i,hn,hr⟩
  · apply bounded_stop
    refine ⟨hinv,{g with phase := .Damage, actor := g.active},rfl,?_,he⟩
    exact full_when_none ((domain h).phase_actor .Damage g.active)
      (show Fits {g with phase := .Damage, actor := g.active} t from hf) hn
  · dsimp only at hr
    subst r
    exact complete hinv rfl ho hf

end CombatAllocationPlan
