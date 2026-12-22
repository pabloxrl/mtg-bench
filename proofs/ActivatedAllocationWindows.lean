import ActivatedAllocationComplete
import AdvancedAllocationCombatSpec

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedAllocationPlan
open ActivatedGlobal CombatReach ActivatedWindowFrames

def waited (g : Game) : Game :=
  {g with actor := InteractionPriority.other g.actor, priority := {g.priority with holder := InteractionPriority.other g.actor, passed := true}}

theorem passes {decks g} (h : State decks g) (live : g.outcome = none)
    (priority : InteractionInvariant.HasPriority g) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ State decks r.2 ∧ ActivatedPassEffect.Effect g r.2 ⦄ := by
  have member : Action.Pass ∈ SpellLegalMenu.menu g := by
    unfold SpellLegalMenu.menu
    split <;> simp [SpellGameMenu.priority,SpellMainMenu.menu]
  apply WP.spec_mono (WP.spec_and (ActivatedGlobalPass.accepted decks g (h.1 live) live priority member)
    (WP.spec_and (ActivatedPendingReplay.applies decks g h.1 h.2 g.actor .Pass)
      (ActivatedPassEffect.passes decks g (h.1 live) live priority member)))
  rintro r ⟨⟨ok,_⟩,⟨inv,pending⟩,effect⟩
  exact ⟨ok,⟨inv,pending⟩,effect⟩

theorem waiting {decks g} (h : State decks g) (live : g.outcome = none)
    (priority : InteractionInvariant.HasPriority g) (first : g.priority.passed = false) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ State decks r.2 ∧ r.2 = waited g ⦄ := by
  apply WP.spec_mono (passes h live priority)
  rintro r ⟨ok,hr,effect⟩
  exact ⟨ok,hr,by simpa [ActivatedPassEffect.Effect,first,waited] using effect⟩

theorem boundary_pass {decks g} (h : State decks g) (live : g.outcome = none)
    (priority : InteractionInvariant.HasPriority g) (first : g.priority.passed = false)
    (empty : g.stack.val = []) :
    Reach Game.apply 2 g (fun r => State decks r ∧
      ∃ pool, InteractionMana.amounts pool = List.replicate 6 0 ∧
        ActivatedBoundaryEffect.Effect (cleared (waited g) pool) r) := by
  refine ⟨.Pass,WP.spec_mono (waiting h live priority first) ?_⟩
  rintro ⟨result,r⟩ ⟨ok,hr,rfl⟩
  refine ⟨ok,.Pass,WP.spec_mono (passes hr live priority) ?_⟩
  rintro ⟨result,r⟩ ⟨ok,hr,effect⟩
  exact ⟨ok,hr,by simpa [ActivatedPassEffect.Effect,waited,empty,ActivatedPassEffect.Boundary] using effect⟩

theorem close_window {decks g} (h : State decks g)
    (phase : g.phase = .Damage) (point : g.priority_point = some .AfterDamage)
    (live : g.outcome = none) (first : g.priority.passed = false) (empty : g.stack.val = []) :
    Bounded Game.apply 4 g (fun r => State decks r ∧ AdvancedAllocationTargets.ClosedAfter g r) := by
  apply AdvancedAllocationTargets.reach_bounded
  apply CombatReach.bind (n := 2) (m := 2) (boundary_pass h live (by simp [InteractionInvariant.HasPriority,point]) first empty)
  rintro middle ⟨hm,pool,zero,effect⟩
  have exact : middle = InteractionEndCombat.ended g pool := by
    simpa [ActivatedBoundaryEffect.Effect,cleared,waited,point,ActivatedBoundaryEffect.opened,InteractionEndCombat.ended] using effect
  subst middle
  apply CombatReach.mono (boundary_pass hm live (by simp [InteractionInvariant.HasPriority,InteractionEndCombat.ended]) rfl empty)
  rintro r ⟨hr,pool',zero',effect⟩
  have active := (h.1 live).state.live.combat.turn.state.core.structural.protocol.active
  have exact : r = InteractionEndCombat.finished g pool' := by
    simpa [ActivatedBoundaryEffect.Effect,cleared,waited,InteractionEndCombat.ended,
      InteractionEndCombat.finished,active] using effect
  exact ⟨hr,Or.inr ⟨pool',point,zero',exact⟩⟩

theorem resume {decks g} (h : State decks g)
    (point : g.priority_point = some .AfterFirstDamage)
    (actor : g.actor = g.active) (protocol : g.priority = ⟨g.active,g.active,false⟩)
    (live : g.outcome = none) (empty : g.stack.val = []) :
    Reach Game.apply 2 g (fun r => State decks r ∧
      ∃ pool, InteractionMana.amounts pool = List.replicate 6 0 ∧
        AdvancedAdvance.Transition (InteractionResumeCombat.closed {g with mana := Array.repeat 2#usize pool}) r) := by
  apply CombatReach.mono (boundary_pass h live (by simp [InteractionInvariant.HasPriority,point]) (by rw [protocol]) empty)
  rintro r ⟨hr,pool,zero,effect⟩
  refine ⟨hr,pool,zero,?_⟩
  simpa [ActivatedBoundaryEffect.Effect,cleared,waited,point,InteractionResumeCombat.closed,actor,protocol] using effect

#print axioms close_window
#print axioms resume
end ActivatedAllocationPlan
