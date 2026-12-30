import SharedCombatCore
import SharedCombatDomain
import SharedPendingDamage
import SharedControlFrame
import SharedCombatClock
import SharedSurvivors

open Aeneas Aeneas.Std mtg_engine
namespace SharedCombatAdvance
open SharedCombatResolve SharedCombatClock AdvancedSurvivors

def opened (g : Game) (point : PriorityPoint) : Game :=
  {g with actor := g.active, priority_point := some point, priority := ⟨g.active, g.active, false⟩}

def finished (g : Game) : Game :=
  {g with combat := alloc.vec.Vec.new Combat, early_participants := alloc.vec.Vec.new U8, first_damage_step := false, priority_point := none, phase := .Main2, actor := g.active}

/-- One damage step is followed by priority. The normal step is never silently
    executed by the first-step transition. -/
inductive Transition (g : Game) : Game → Prop where
  | pending (i : Usize) (h : AdvancedPending.Next g (some i)) : Transition g g
  | terminal (resolved : Game) (hn : AdvancedPending.Next g none)
      (effect : SharedCombatResolve.Effect g resolved) (over : resolved.outcome ≠ none) :
      Transition g (finished resolved)
  | normal (resolved pruned : Game) (hn : AdvancedPending.Next g none)
      (effect : SharedCombatResolve.Effect g resolved) (live : resolved.outcome = none)
      (normal : resolved.first_damage_step = false)
      (frame : pruned = {nextStep resolved with combat := pruned.combat})
      (retained : pruned.combat.val.map TwoDeck.combat = entries (nextStep resolved) resolved.combat.val) :
      Transition g (opened pruned .AfterDamage)
  | early (resolved pruned : Game) (hn : AdvancedPending.Next g none)
      (effect : SharedCombatResolve.Effect g resolved) (live : resolved.outcome = none)
      (first : resolved.first_damage_step = true)
      (frame : pruned = {nextStep resolved with combat := pruned.combat})
      (retained : pruned.combat.val.map TwoDeck.combat = entries (nextStep resolved) resolved.combat.val) :
      Transition g (opened pruned .AfterFirstDamage)

theorem combat_frame (g r : Game) (effect : SharedCombatResolve.Effect g r) : r.combat = g.combat := by
  obtain ⟨ledger,al,dl,m0,m1,cleared,_,_,_,_,_,removed,state⟩ := effect
  obtain ⟨batch,s0,s1,pending,h0,h1,frame⟩ := removed
  rw [state]
  split_ifs <;> rw [frame] <;> rfl

theorem assigned_bound (g : Game) (h : SharedCombatResolve.Domain g) :
    ∀ c ∈ g.combat.val, c.assigned.length ≤ 240 ∧
      c.assigned_player.val + CombatAllocation.total c.assigned.val ≤ 41 := by
  intro c hc
  have entry := h.entries c hc
  have assigned := (h.assignedPower c hc).2
  have maximum : SharedCombatBudget.potential g g.active c.attacker ≤ 41 := by
    unfold SharedCombatBudget.potential SpellCombatLookupBudget.potential
    cases found : (board g g.active).val.find? (fun p => p.id == c.attacker) with
    | none => simp [found]
    | some p =>
      simpa [found,SharedCombatBudget.effectivePower] using h.powerMax g.active p (List.mem_of_find?_eq_some found)
  exact ⟨by omega,assigned.trans maximum⟩

@[step] theorem advance (decks : Player → cards.Deck) (g : Game)
    (before : SharedDefinedCore.Core decks g) (h : SharedCombatResolve.Domain g) :
    Game.advance_damage g ⦃ r => Transition g r ∧ SharedDefinedCore.Core decks r ⦄ := by
  unfold Game.advance_damage
  step with SharedPendingDamage.checked g h.combats (h.boards _) (h.unique _) (h.cards _)
    (h.powerBounds _) (assigned_bound g h) as ⟨pending,hp⟩
  cases pending with
  | some i =>
    simp only [Option.isSome_some, ↓reduceIte, WP.spec_ok]
    exact ⟨Transition.pending i hp,before⟩
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    step with (WP.spec_and (SharedCombatResolve.resolve g h) (SharedCombatCore.resolves decks g before h)) as ⟨resolved,he,after⟩
    cases ho : resolved.outcome with
    | some outcome =>
      simp only [Option.isSome_some, ↓reduceIte, Game.finish_combat, bind_ok, WP.spec_ok]
      exact ⟨Transition.terminal resolved hp he (by simp [ho]),
        SharedControlFrame.preserves decks resolved _ after rfl rfl rfl rfl⟩
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      have basic := SharedCombatDomain.blockers decks resolved after.toRecipe
      have combat := combat_frame g resolved he
      cases hf : resolved.first_damage_step with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have retain := SharedSurvivors.retain resolved
          (by simpa only [combat] using h.combats) basic.boards basic.unique
          (by intro c hc; rw [combat] at hc; exact (h.entries c hc).1)
        have same : nextStep resolved = resolved := by simp [nextStep, ← hf]
        step with retain as ⟨pruned,frame,retained⟩
        have kept := SharedControlFrame.preserves decks resolved pruned after
          (by rw [frame]) (by rw [frame]) (by rw [frame]) (by rw [frame])
        simp only [Game.open_priority, interaction.PriorityWindow.new, bind_ok, WP.spec_ok]
        refine ⟨Transition.normal resolved pruned hp he ho hf ?_ ?_,
          SharedControlFrame.preserves decks pruned _ kept rfl rfl rfl rfl⟩
        · simpa only [same] using frame
        · simpa only [same] using retained
      | true =>
        simp only [↓reduceIte]
        have retain := SharedSurvivors.retain (nextStep resolved)
          (by simpa only [nextStep,combat] using h.combats) basic.boards basic.unique
          (by intro c hc; change c ∈ resolved.combat.val at hc; rw [combat] at hc; exact (h.entries c hc).1)
        simp only [nextStep,ho] at retain
        step with retain as ⟨pruned,frame,retained⟩
        have kept := SharedControlFrame.preserves decks resolved pruned after
          (by rw [frame]) (by rw [frame]) (by rw [frame]) (by rw [frame])
        simp only [Game.open_priority, interaction.PriorityWindow.new, bind_ok, WP.spec_ok]
        refine ⟨Transition.early resolved pruned hp he ho hf ?_ ?_,
          SharedControlFrame.preserves decks pruned _ kept rfl rfl rfl rfl⟩
        · simpa only [nextStep,ho] using frame
        · simpa only [nextStep,ho] using retained

#print axioms assigned_bound
#print axioms advance
end SharedCombatAdvance
