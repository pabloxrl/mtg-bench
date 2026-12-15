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
    (hp : g.phase = .Damage) (ho : g.outcome = none) (ht : Fits g t)
    (fuel : Nat) (hf : 201 - assigned g ≤ fuel) :
    Bounded Game.apply fuel g (fun r => CombatInvariant.Inv decks r ∧ Resolved g t r) := by
  induction fuel generalizing g with
  | zero =>
    have hb := assigned_bound (CombatPending.domain h)
    omega
  | succ fuel ih =>
    obtain ⟨a,ha⟩ := choose h hp ho ht
    refine Or.inr ⟨a,WP.spec_mono ha ?_⟩
    rintro ⟨result,r⟩ ⟨hok,hinv,mid,hfit,hd,hs,hinc,hphase,hout,he⟩
    refine ⟨hok,?_⟩
    have he' := he
    cases he with
    | pending i hnext =>
      have hb := assigned_bound hd
      change assigned r = assigned g + 1 at hinc
      have hnextfuel : 201 - assigned r ≤ fuel := by omega
      apply bounded_mono (ih hinv (hphase.trans hp) (hout.trans ho) hfit hnextfuel)
      rintro after ⟨hv,full,hfull,hcomplete,hn,heffect⟩
      exact ⟨hv,full,hfull.trans hs,hcomplete,hn,heffect⟩
    | normal first hn hf heffect =>
      exact bounded_stop ⟨hinv,resolved hd hfit hs hn he'⟩
    | early_terminal first hn hf heffect hout =>
      exact bounded_stop ⟨hinv,resolved hd hfit hs hn he'⟩
    | early_pending first second i hn hf heffect hout hr hnext =>
      exact bounded_stop ⟨hinv,resolved hd hfit hs hn he'⟩
    | early_normal first second last hn hf heffect hout hr hnext hlast =>
      exact bounded_stop ⟨hinv,resolved hd hfit hs hn he'⟩

theorem complete {decks g t} (h : CombatInvariant.Inv decks g)
    (hp : g.phase = .Damage) (ho : g.outcome = none) (ht : Fits g t) :
    Bounded Game.apply 201 g (fun r => CombatInvariant.Inv decks r ∧ Resolved g t r) :=
  complete_bounded h hp ho ht 201 (by omega)

theorem snapshot_first {g h} (he : snapshot g = snapshot h) :
    g.first_damage_step = h.first_damage_step := by
  simp only [snapshot,Prod.mk.injEq] at he
  tauto

/-- A completed step either finishes combat or reaches the sole remaining,
    normal step with a live game. It cannot create another early step. -/
theorem boundary {g t r} (h : Resolved g t r) :
    r.phase = .Main2 ∨
    (g.first_damage_step = true ∧ r.first_damage_step = false ∧ r.outcome = none) := by
  obtain ⟨full,hs,_,hn,he⟩ := h
  cases he with
  | pending i hp =>
    obtain ⟨_,c,hc,hpending,_⟩ := hp
    have hz := hn c (List.mem_of_getElem? hc)
    simp [hz] at hpending
  | normal => exact Or.inl rfl
  | early_terminal => exact Or.inl rfl
  | early_normal => exact Or.inl rfl
  | early_pending first second i hnext hf he hout hr hp =>
    refine Or.inr ⟨(snapshot_first hs).symm.trans hf,?_,?_⟩
    · rw [hr.1]; rfl
    · rw [hr.1]; exact hout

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
    (hr : r.phase ≠ .Main2) :
    g.first_damage_step = true ∧ r.first_damage_step = false ∧
      r.phase = .Damage ∧ r.outcome = none ∧ Zero r := by
  obtain ⟨full,hs,_,hn,he⟩ := h
  cases he with
  | pending i hp =>
    obtain ⟨_,c,hc,hpending,_⟩ := hp
    have hz := hn c (List.mem_of_getElem? hc)
    simp [hz] at hpending
  | normal => exact False.elim (hr rfl)
  | early_terminal => exact False.elim (hr rfl)
  | early_normal => exact False.elim (hr rfl)
  | early_pending first second i hnext hf he hout hprune hpending =>
    refine ⟨(snapshot_first hs).symm.trans hf,?_,?_,?_,pruned_zero hprune⟩
    · rw [hprune.1]; rfl
    · rw [hprune.1]
      exact (AdvancedClock.effect_frames he).2.1.trans ((snapshot_phase hs).trans hp)
    · rw [hprune.1]; exact hout

end AdvancedAllocationTargets
