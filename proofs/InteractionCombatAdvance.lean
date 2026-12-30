import LegacyCharacteristics
import AdvancedStepDomain
import InteractionBoundaries

open Aeneas Aeneas.Std mtg_engine
namespace InteractionCombatAdvance
open AdvancedResolve AdvancedClock AdvancedPreservation AdvancedSurvivors AdvancedStepDomain

def opened (g : Game) (point : PriorityPoint) : Game :=
  {g with actor := g.active, priority_point := some point, priority := ⟨g.active, g.active, false⟩}

def finished (g : Game) : Game :=
  {g with combat := alloc.vec.Vec.new Combat, early_participants := alloc.vec.Vec.new U8, first_damage_step := false, priority_point := none, phase := .Main2, actor := g.active}

/-- One damage step is followed by priority. The normal step is never silently
    executed by the first-step transition. -/
inductive Transition (g : Game) : Game → Prop where
  | pending (i : Usize) (h : AdvancedPending.Next g (some i)) : Transition g g
  | terminal (resolved : Game) (hn : AdvancedPending.Next g none)
      (effect : AdvancedResolve.Effect g resolved) (over : resolved.outcome ≠ none) :
      Transition g (finished resolved)
  | normal (resolved pruned : Game) (hn : AdvancedPending.Next g none)
      (effect : AdvancedResolve.Effect g resolved) (live : resolved.outcome = none)
      (normal : resolved.first_damage_step = false)
      (frame : pruned = {nextStep resolved with combat := pruned.combat})
      (retained : pruned.combat.val.map TwoDeck.combat = entries (nextStep resolved) resolved.combat.val) :
      Transition g (opened pruned .AfterDamage)
  | early (resolved pruned : Game) (hn : AdvancedPending.Next g none)
      (effect : AdvancedResolve.Effect g resolved) (live : resolved.outcome = none)
      (first : resolved.first_damage_step = true)
      (frame : pruned = {nextStep resolved with combat := pruned.combat})
      (retained : pruned.combat.val.map TwoDeck.combat = entries (nextStep resolved) resolved.combat.val) :
      Transition g (opened pruned .AfterFirstDamage)

@[step] theorem advance (g : Game) (h : AdvancedResolve.Domain g)
    (allocations : ∀ c ∈ g.combat.val,
      c.assigned_player.val + CombatAllocation.total c.assigned.val ≤ 23) :
    Game.advance_damage g ⦃ r => Transition g r ⦄ := by
  unfold Game.advance_damage
  step with AdvancedPending.checked g (by have := h.combat_bound; omega) (h.boards _) (h.unique _) (h.cards _)
    (by
      intro p hp
      have hb := AdvancedAccumulate.power_bound p.card (h.cards _ p hp)
      have ht := h.powerBudget _ p hp
      exact LegacyCharacteristics.power p (h.physical _ p hp) (h.counters _ p hp) (by omega) ⟨ht.1, by omega⟩)
    (fun c hc => ⟨by have he := h.entries c hc; omega, allocations c hc⟩) as ⟨pending, hp⟩
  cases pending with
  | some i =>
    simp only [Option.isSome_some, ↓reduceIte, WP.spec_ok]
    exact Transition.pending i hp
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    step with AdvancedResolve.resolve g h as ⟨resolved, he⟩
    cases ho : resolved.outcome with
    | some outcome =>
      simp only [Option.isSome_some, ↓reduceIte, Game.finish_combat, bind_ok, WP.spec_ok]
      exact Transition.terminal resolved hp he (by simp [ho])
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      cases hf : resolved.first_damage_step with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have basic := effect_basic_domain he h.toDomain
        have combat := effect_combat he
        have retain := AdvancedSurvivors.retain resolved
          (by have bound := h.combat_bound; simp only [nextStep, combat]; omega)
          basic.boards basic.unique
          (by intro c hc; change c ∈ resolved.combat.val at hc; rw [combat] at hc; exact (h.entries c hc).1)
        have same : nextStep resolved = resolved := by simp [nextStep, ← hf]
        step with retain as ⟨pruned, frame, retained⟩
        simp only [Game.open_priority, interaction.PriorityWindow.new, bind_ok, WP.spec_ok]
        apply Transition.normal resolved pruned hp he ho hf
        · simpa only [same] using frame
        · simpa only [same] using retained
      | true =>
        simp only [↓reduceIte]
        have basic := effect_basic_domain he h.toDomain
        have combat := effect_combat he
        have retain := AdvancedSurvivors.retain (nextStep resolved)
          (by have bound := h.combat_bound; simp only [nextStep, combat]; omega)
          basic.boards basic.unique
          (by intro c hc; change c ∈ resolved.combat.val at hc; rw [combat] at hc; exact (h.entries c hc).1)
        simp only [nextStep, ho] at retain
        step with retain as ⟨pruned, frame, retained⟩
        simp only [Game.open_priority, interaction.PriorityWindow.new, bind_ok, WP.spec_ok]
        apply Transition.early resolved pruned hp he ho hf
        · simpa only [nextStep, ho] using frame
        · simpa only [nextStep, ho] using retained

end InteractionCombatAdvance
