import AdvancedAllocationChoice

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedAllocationTargets
open CombatReach

/-- The selected step's complete matrix precedes the simultaneous damage
    transition. The result may request a new matrix for normal damage. -/
def Resolved (before : Game) (t : Target) (after : Game) : Prop := ∃ full,
  snapshot full = snapshot before ∧ Full full t ∧ AdvancedPending.Next full none ∧
  AdvancedAdvance.Transition full after

theorem resolved {before full after t} (hd : CombatPending.Domain full) (ht : Fits full t)
    (hs : snapshot full = snapshot before) (hn : AdvancedPending.Next full none)
    (he : AdvancedAdvance.Transition full after) : Resolved before t after :=
  ⟨full,hs,full_when_none hd ht ((CombatPending.next_equiv hd none).mpr hn),hn,he⟩

/-- Every admissible blocker/player matrix is realized by actual API choices.
    A target's player column obeys trample lethality; blocker columns stay unordered. -/
theorem complete_bounded {decks g t} (h : CombatInvariant.Inv decks g)
    (hp : g.phase = .Damage) (point : g.priority_point = none)
    (holder : g.priority.holder = g.active) (ho : g.outcome = none) (ht : Fits g t)
    (fuel : Nat) (hf : 201 - assigned g ≤ fuel) :
    Bounded Game.apply fuel g (fun r => CombatInvariant.Inv decks r ∧ Resolved g t r) := by
  induction fuel generalizing g with
  | zero =>
    have hb := assigned_bound (CombatPending.domain h)
    omega
  | succ fuel ih =>
    obtain ⟨a,ha⟩ := choose h hp point holder ho ht
    refine Or.inr ⟨a,WP.spec_mono ha ?_⟩
    rintro ⟨result,r⟩ ⟨hok,hinv,mid,hfit,hd,hs,hinc,hphase,hout,he⟩
    refine ⟨hok,?_⟩
    have he' := he
    cases he with
    | pending i hnext =>
      have hb := assigned_bound hd
      change assigned r = assigned g + 1 at hinc
      have hnextfuel : 201 - assigned r ≤ fuel := by omega
      have hpoint : r.priority_point = none := by
        have hs' := hs
        simp only [snapshot,Prod.mk.injEq] at hs'
        exact (by tauto : r.priority_point = g.priority_point) |>.trans point
      have hholder : r.priority.holder = r.active := by
        have hs' := hs
        simp only [snapshot,Prod.mk.injEq] at hs'
        have active : r.active = g.active := by tauto
        have protocol : r.priority = g.priority := by tauto
        rw [protocol,active,holder]
      apply bounded_mono (ih hinv (hphase.trans hp) hpoint hholder (hout.trans ho) hfit hnextfuel)
      rintro after ⟨hv,full,hfull,hcomplete,hn,heffect⟩
      exact ⟨hv,full,hfull.trans hs,hcomplete,hn,heffect⟩
    | terminal result hn effect over =>
      exact bounded_stop ⟨hinv,resolved hd hfit hs hn he'⟩
    | normal result pruned hn effect live normal frame retained =>
      exact bounded_stop ⟨hinv,resolved hd hfit hs hn he'⟩
    | early result pruned hn effect live first frame retained =>
      exact bounded_stop ⟨hinv,resolved hd hfit hs hn he'⟩

theorem complete {decks g t} (h : CombatInvariant.Inv decks g)
    (hp : g.phase = .Damage) (point : g.priority_point = none)
    (holder : g.priority.holder = g.active) (ho : g.outcome = none) (ht : Fits g t) :
    Bounded Game.apply 201 g (fun r => CombatInvariant.Inv decks r ∧ Resolved g t r) :=
  complete_bounded h hp point holder ho ht 201 (by omega)

theorem snapshot_first {g h} (he : snapshot g = snapshot h) :
    g.first_damage_step = h.first_damage_step := by
  simp only [snapshot,Prod.mk.injEq] at he
  tauto

/-- A completed matrix exposes its actual damage priority window, or ends a
    terminal combat. First-strike damage never silently executes normal damage. -/
theorem boundary {g t r} (h : Resolved g t r) :
    r.phase = .Main2 ∨ r.priority_point = some .AfterDamage ∨
    (g.first_damage_step = true ∧ r.first_damage_step = false ∧
      r.outcome = none ∧ r.priority_point = some .AfterFirstDamage) := by
  obtain ⟨full,hs,_,hn,he⟩ := h
  cases he with
  | pending i hp =>
    obtain ⟨_,c,hc,hpending,_⟩ := hp
    have hz := hn c (List.mem_of_getElem? hc)
    simp [hz] at hpending
  | terminal => exact Or.inl rfl
  | normal => exact Or.inr (Or.inl rfl)
  | early result pruned hnext effect live first frame retained =>
    refine Or.inr (Or.inr ⟨?_,?_,?_,rfl⟩)
    · exact (snapshot_first hs).symm.trans ((AdvancedClock.effect_frames effect).2.2.1.symm.trans first)
    · change pruned.first_damage_step = false
      rw [frame]
      rfl
    · change pruned.outcome = none
      rw [frame]
      exact live

def Zero (g : Game) : Prop := ∀ c ∈ g.combat.val,
  CombatAllocation.total c.assigned.val = 0 ∧ c.assigned_player.val = 0

theorem snapshot_phase {g h} (he : snapshot g = snapshot h) : g.phase = h.phase := by
  simp only [snapshot,Prod.mk.injEq] at he
  tauto

theorem pruned_zero {first second} (h : AdvancedAdvance.Pruned first second) : Zero second := by
  intro c hc
  have hm : TwoDeck.combat c ∈ AdvancedSurvivors.entries (AdvancedClock.nextStep first) first.combat.val := by
    rw [← h.2]
    exact List.mem_map.mpr ⟨c,hc,rfl⟩
  obtain ⟨d,hd,he⟩ := List.mem_map.mp hm
  have hs := congrArg (fun c : TwoDeck.Combat => c.assigned.sum) he
  have hf := congrArg TwoDeck.Combat.assignedPlayer he
  constructor
  · simpa [AdvancedSurvivors.entry,TwoDeck.combat,CombatAllocation.total] using hs.symm
  · simpa [AdvancedSurvivors.entry,TwoDeck.combat] using hf.symm

theorem unfinished {g t r} (h : Resolved g t r) (hp : g.phase = .Damage)
    (early : r.priority_point = some .AfterFirstDamage) :
    g.first_damage_step = true ∧ r.first_damage_step = false ∧
      r.phase = .Damage ∧ r.outcome = none ∧ Zero r := by
  obtain ⟨full,hs,_,hn,he⟩ := h
  cases he with
  | pending i hp =>
    obtain ⟨_,c,hc,hpending,_⟩ := hp
    have hz := hn c (List.mem_of_getElem? hc)
    simp [hz] at hpending
  | terminal => simp [InteractionCombatAdvance.finished] at early
  | normal => simp [InteractionCombatAdvance.opened] at early
  | early result pruned hnext effect live first frame retained =>
    refine ⟨?_,?_,?_,?_,?_⟩
    · exact (snapshot_first hs).symm.trans ((AdvancedClock.effect_frames effect).2.2.1.symm.trans first)
    · change pruned.first_damage_step = false
      rw [frame]
      rfl
    · change pruned.phase = .Damage
      rw [frame]
      exact (AdvancedClock.effect_frames effect).2.1.trans ((snapshot_phase hs).trans hp)
    · change pruned.outcome = none
      rw [frame]
      exact live
    · change Zero pruned
      exact pruned_zero ⟨frame,retained⟩

/-- Completed allocation retains the empty stack and opens active-player
    priority, unless combat has terminated. -/
theorem window_frame {g t r} (h : Resolved g t r) (phase : g.phase = .Damage)
    (empty : g.stack.val = []) :
    r.phase = .Main2 ∨ (r.phase = .Damage ∧ r.outcome = none ∧ r.actor = r.active ∧
      r.priority = ⟨r.active,r.active,false⟩ ∧ r.stack.val = []) := by
  obtain ⟨full,hs,_,hn,he⟩ := h
  have fullphase : full.phase = .Damage := (snapshot_phase hs).trans phase
  have fullstack : full.stack.val = [] := by
    have same : full.stack = g.stack := by
      simp only [snapshot,Prod.mk.injEq] at hs
      tauto
    rw [same,empty]
  cases he with
  | pending i hp =>
    obtain ⟨_,c,hc,hpending,_⟩ := hp
    have hz := hn c (List.mem_of_getElem? hc)
    simp [hz] at hpending
  | terminal => exact Or.inl rfl
  | normal result pruned hnext effect live first frame retained
  | early result pruned hnext effect live first frame retained =>
    refine Or.inr ⟨?_,?_,rfl,rfl,?_⟩
    · change pruned.phase = .Damage
      rw [frame]
      exact (AdvancedClock.effect_frames effect).2.1.trans fullphase
    · change pruned.outcome = none
      rw [frame]
      exact live
    · change pruned.stack.val = []
      rw [frame,AdvancedEffectFacts.frame effect]
      exact fullstack

end AdvancedAllocationTargets
