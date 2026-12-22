import ActivatedAllocationChoice
import AdvancedAllocationComplete

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedAllocationPlan
open CombatReach AdvancedAllocationTargets

theorem complete_bounded {decks g t} (h : State decks g)
    (hp : g.phase = .Damage) (point : g.priority_point = none)
    (holder : g.priority.holder = g.active) (ho : g.outcome = none) (ht : Fits g t)
    (fuel : Nat) (hf : 201 - assigned g ≤ fuel) :
    Bounded Game.apply fuel g (fun r => State decks r ∧ Resolved g t r) := by
  induction fuel generalizing g with
  | zero =>
    have hb := assigned_bound (h.1 ho) ho
    omega
  | succ fuel ih =>
    obtain ⟨a,ha⟩ := choose h hp point holder ho ht
    refine Or.inr ⟨a,WP.spec_mono ha ?_⟩
    rintro ⟨result,r⟩ ⟨hok,hinv,mid,hfit,hd,hs,hinc,hphase,hout,he⟩
    refine ⟨hok,?_⟩
    have he' := he
    cases he with
    | pending i hnext =>
      have hb := assigned_bound (hinv.1 (hout.trans ho)) (hout.trans ho)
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

theorem complete {decks g t} (h : State decks g)
    (hp : g.phase = .Damage) (point : g.priority_point = none)
    (holder : g.priority.holder = g.active) (ho : g.outcome = none) (ht : Fits g t) :
    Bounded Game.apply 201 g (fun r => State decks r ∧ Resolved g t r) :=
  complete_bounded h hp point holder ho ht 201 (by omega)

#print axioms complete
end ActivatedAllocationPlan
