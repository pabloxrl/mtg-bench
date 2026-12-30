import ActivatedFlowDeclarations

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedFlowDamage
open ActivatedFlow ActivatedFlowWindows InteractionCombatAdvance

theorem transition (g r : Game) (valid : Valid g) (phase : g.phase = .Damage)
    (step : Transition g r) : Valid r := by
  cases step with
  | pending _ _ => exact valid
  | terminal resolved _ effect _ =>
    have turn : resolved.turn = g.turn := (AdvancedClock.effect_frames effect).1
    apply priority_valid
    · simp [InteractionInvariant.HasPriority,finished]
    · trivial
    · simpa only [finished,turn] using valid.positive
    · intros; rfl
    · simp [finished]
  | normal resolved pruned _ effect _ normal frame shape
  | early resolved pruned _ effect _ normal frame shape =>
    have turn : resolved.turn = g.turn := (AdvancedClock.effect_frames effect).1
    have oldPhase : resolved.phase = g.phase := (AdvancedClock.effect_frames effect).2.1
    rw [frame]
    apply priority_valid
    · simp [InteractionInvariant.HasPriority,opened]
    · simp [InteractionControl.Window,opened,AdvancedClock.nextStep,oldPhase,phase]
    · simpa only [opened,AdvancedClock.nextStep,turn] using valid.positive
    · simp [Quiet,opened,AdvancedClock.nextStep,oldPhase,phase]
    · simp [opened,AdvancedClock.nextStep]

theorem allocated (g : Game) (valid : Valid g) (phase : g.phase = .Damage)
    (i : Usize) (c : Combat) (xs : alloc.vec.Vec U16) (face : U16) :
    Valid (ActivatedAllocationFrame.allocated g i c xs face) := by
  refine ⟨⟨valid.compatible.window,valid.compatible.closed⟩,valid.positive,?_,
    valid.stack,valid.mana,valid.activeActor,valid.blockActor,valid.snapshot⟩
  simp [Quiet,ActivatedAllocationFrame.allocated,phase]

@[step] theorem advance (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTightPriority.Domain decks g) (valid : Valid g) (live : g.outcome = none)
    (allocations : ActivatedResolverDomain.Allocations g)
    (phase : g.phase = .Damage) (point : g.priority_point = none) :
    Game.advance_damage g ⦃ r => Valid r ⦄ := by
  apply WP.spec_mono (ActivatedAdvanceDamage.advance decks g domain live allocations phase point valid.snapshot)
  exact fun r h => transition g r valid phase h.1

@[step] theorem advance_empty (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTightPriority.Domain decks g) (valid : Valid g) (live : g.outcome = none)
    (allocations : ActivatedResolverDomain.Allocations g)
    (phase : g.phase = .Damage) (point : g.priority_point = none) :
    Game.advance_damage g ⦃ r => Valid r ∧ r.triggers.pending.val = [] ⦄ := by
  apply WP.spec_mono (ActivatedAdvanceDamage.advance decks g domain live allocations phase point valid.snapshot)
  intro r h
  exact ⟨transition g r valid phase h.1,by
    rw [TriggerLegacyCombat.transition h.1]
    exact domain.live.combat.turn.state.core.structural.triggers_empty⟩

@[step] theorem assigned (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTightPriority.Domain decks g) (valid : Valid g) (live : g.outcome = none)
    (allocations : ActivatedResolverDomain.Allocations g)
    (phase : g.phase = .Damage) (point : g.priority_point = none)
    (i : Usize) (c : Combat) (selected : g.combat.val[i.val]? = some c)
    (xs : alloc.vec.Vec U16) (face : U16) (length : xs.length = c.assigned.length)
    (sum : face.val + CombatAllocation.total xs.val ≤ CombatPending.attackPower g c.attacker) :
    Game.advance_damage (ActivatedAllocationFrame.allocated g i c xs face) ⦃ r => Valid r ⦄ := by
  apply WP.spec_mono (ActivatedAdvanceDamage.assigned decks g domain live allocations phase point valid.snapshot i c selected xs face length sum)
  exact fun r h => transition _ r (allocated g valid phase i c xs face) phase h.1

@[step] theorem assign_player (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTightPriority.Domain decks g) (valid : Valid g) (live : g.outcome = none)
    (allocations : ActivatedResolverDomain.Allocations g)
    (phase : g.phase = .Damage) (point : g.priority_point = none)
    (attacker : U8) (actions : List Action) (menu : CombatAssignMenu.Menu g actions)
    (member : Action.AssignPlayer attacker ∈ actions) :
    Game.apply g g.actor (.AssignPlayer attacker) ⦃ r => r.1 = .Ok () ∧ Valid r.2 ⦄ := by
  apply ActivatedAssignPlayer.assign decks g domain allocations phase point live attacker actions menu member Valid
  intro i c v selected sum
  exact assigned decks g domain valid live allocations phase point i c selected c.assigned v rfl sum

@[step] theorem assign_blocker (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedTightPriority.Domain decks g) (valid : Valid g) (live : g.outcome = none)
    (allocations : ActivatedResolverDomain.Allocations g)
    (phase : g.phase = .Damage) (point : g.priority_point = none)
    (attacker blocker : U8) (actions : List Action) (menu : CombatAssignMenu.Menu g actions)
    (member : Action.Assign attacker blocker ∈ actions) :
    Game.apply g g.actor (.Assign attacker blocker) ⦃ r => r.1 = .Ok () ∧ Valid r.2 ⦄ := by
  apply ActivatedAssignBlocker.assign decks g domain allocations phase point live attacker blocker actions menu member Valid
  intro i c xs selected length sum
  exact assigned decks g domain valid live allocations phase point i c selected xs c.assigned_player length sum

#print axioms transition
#print axioms advance
#print axioms assign_player
#print axioms assign_blocker
end ActivatedFlowDamage
