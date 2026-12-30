import AdvancedEarly
import AdvancedPostGame

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedTransitionInvariant
open AdvancedResolve AdvancedClock AdvancedCombatData AdvancedAdvance InteractionCombatAdvance

/-- A resolved step prunes dead combat references before exposing priority.
    Card conservation and surviving combat relationships compose across either
    the first or normal damage step, without silently taking the next step. -/
theorem priority_preserved {decks g initial resolved pruned} (h : CombatInvariant.Inv decks g)
    (hp : g.phase = .Block ∨ g.phase = .Damage) (point : g.priority_point = none)
    (hd : AdvancedAdvance.Domain initial) (hdata : Data decks g initial)
    (hbasis : AdvancedAllocationDomain.Basis g initial)
    (halive : ∀ p, 0 < (seatAt initial p).life.val)
    (effect : AdvancedResolve.Effect initial resolved) (live : resolved.outcome = none)
    (frame : pruned = {nextStep resolved with combat := pruned.combat})
    (retained : pruned.combat.val.map TwoDeck.combat = AdvancedSurvivors.entries (nextStep resolved) resolved.combat.val)
    (window : PriorityPoint) (hl : WindowValid (opened pruned window))
    (clock : TwoDeck.LifeClock (TwoDeck.abstract (opened pruned window))) :
    CombatInvariant.Inv decks (opened pruned window) := by
  have turn : (opened pruned window).turn = initial.turn := by
    rw [frame]
    exact (effect_frames effect).1
  have bounded := InteractionCombatClock.bounded _ hl (by rw [turn]; exact hd.turn_max)
  have bound : ∀ p, (seatAt resolved p).life.val ≤ 40000 := by
    intro p
    have hb := bounded p
    rw [frame] at hb
    exact hb
  have afterData := AdvancedCombatData.effect hdata hd.toResolve effect bound hd.effective_toughness hd.lands_outside
  have data := AdvancedCombatData.pruned afterData ⟨frame,retained⟩
  have entries : pruned.combat.val.map TwoDeck.combat = AdvancedSurvivors.entries pruned g.combat.val := by
    calc
      _ = AdvancedSurvivors.entries (nextStep resolved) resolved.combat.val := retained
      _ = AdvancedSurvivors.entries pruned initial.combat.val := by rw [frame,AdvancedStepDomain.effect_combat effect]; rfl
      _ = AdvancedSurvivors.entries pruned g.combat.val := hbasis pruned
  have groups := AdvancedPrunedEntries.retained h data.origins
    (by rw [data.frame]) (by rw [data.frame]) entries
  have alive : ∀ p, 0 < (seatAt pruned p).life.val := by
    have hf := AdvancedEffectFacts.alive effect halive live
    rw [frame]
    exact hf
  refine ⟨?_,data.budget,clock,SpellResourceAllocation.seats_eq _ _ data.resources rfl,(by rw [data.frame]; exact h.triggers_empty),data.plain,h.legacy⟩
  exact AdvancedPendingInvariant.priority_assembled h hp point data
    (by rw [frame]; exact live) window groups.1 groups.2.1 groups.2.2 alive

theorem preserved {decks g initial after} (h : CombatInvariant.Inv decks g)
    (hp : g.phase = .Block ∨ g.phase = .Damage) (point : g.priority_point = none)
    (holder : g.priority.holder = g.active) (ho : g.outcome = none)
    (hd : AdvancedAdvance.Domain initial) (hdata : Data decks g initial)
    (hbasis : AdvancedAllocationDomain.Basis g initial)
    (hnone : initial.outcome = none) (halive : ∀ p, 0 < (seatAt initial p).life.val)
    (he : ∀ c ∈ (TwoDeck.abstract initial).combat, CombatState.Entry (TwoDeck.abstract initial) c)
    (ha : ((TwoDeck.abstract initial).combat.map TwoDeck.Combat.attacker).Nodup)
    (hb : ((TwoDeck.abstract initial).combat.flatMap TwoDeck.Combat.blockers).Nodup)
    (ht : AdvancedAdvance.Transition initial after) (hl : WindowValid after) : CombatInvariant.Inv decks after := by
  have clock := AdvancedBoundary.clock ht hl hd.snapshot
  cases ht with
  | pending i hn =>
    exact AdvancedPendingInvariant.assembled h hp point hdata hnone hn clock he ha hb halive
  | terminal resolved hn effect over =>
    have eq : finished resolved = finish resolved := by
      rw [AdvancedEffectFacts.frame effect, hdata.frame]
      simp [finished,finish,point]
    have closed : (finish resolved).priority_point = none := by
      rw [AdvancedEffectFacts.frame effect,hdata.frame]
      exact point
    rw [eq] at hl ⊢
    exact AdvancedPostGame.resolution h hp point holder ho hdata hd.toResolve hd.effective_toughness hd.lands_outside hnone effect
      (window_decision _ closed hl)
  | normal resolved pruned hn effect live normal frame retained =>
    exact priority_preserved h hp point hd hdata hbasis halive effect live frame retained .AfterDamage hl clock
  | early resolved pruned hn effect live first frame retained =>
    exact priority_preserved h hp point hd hdata hbasis halive effect live frame retained .AfterFirstDamage hl clock

end AdvancedTransitionInvariant
