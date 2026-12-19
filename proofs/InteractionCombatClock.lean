import InteractionCombatAdvance

open Aeneas Aeneas.Std mtg_engine
namespace InteractionCombatClock
open AdvancedResolve AdvancedClock AdvancedPreservation InteractionCombatAdvance

/-- Completed normal damage retains its current-turn credit during the priority
    windows before the engine enters its second main phase. -/
def ceiling (g : Game) : Nat :=
  match g.priority_point with
  | some .AfterDamage | some .EndCombat => 20 + 400 * (g.turn.val - 1) + 400
  | _ => AdvancedClock.ceiling g

def Valid (g : Game) : Prop := ∀ p, (seatAt g p).life.val ≤ ceiling g

theorem from_legacy (g : Game) (h : AdvancedClock.LifeValid g) : Valid g := by
  intro p
  have before := h p
  have bound := allowance_bound g.phase g.first_damage_step g.early_participants.val
  unfold ceiling
  split <;> try exact before
  all_goals unfold AdvancedClock.ceiling at before; omega

theorem bounded (g : Game) (h : Valid g) (turn : g.turn.val ≤ 83) :
    ∀ p, (seatAt g p).life.val ≤ 40000 := by
  intro p
  have before := h p
  have bound := allowance_bound g.phase g.first_damage_step g.early_participants.val
  unfold ceiling at before
  split at before <;> try (unfold AdvancedClock.ceiling at before)
  all_goals omega

theorem preserves (g r : Game) (domain : AdvancedResolve.Domain g)
    (life : AdvancedClock.LifeValid g) (phase : g.phase = .Damage)
    (snapshot : g.first_damage_step = true → g.early_participants.val ≠ [])
    (blocks : AdvancedBudget.blockersCount g g.combat.length ≤ 40)
    (allocations : ∀ c ∈ g.combat.val,
      c.assigned_player.val + CombatAllocation.total c.assigned.val ≤ 5)
    (transition : Transition g r) : Valid r := by
  have growth {out : Game} (effect : AdvancedResolve.Effect g out) :=
    effect_gain_bound effect domain.toDomain domain.combat_bound blocks
      (fun c hc => ⟨(domain.entries c hc).2.1, allocations c hc⟩)
  cases transition with
  | pending i pending => exact from_legacy g life
  | terminal out pending effect over =>
    have checked : AdvancedClock.LifeValid (finish out) := by
      cases hf : g.first_damage_step
      · exact normal_preserves effect life phase hf (growth effect)
      · exact early_finish_preserves effect life phase hf (growth effect)
    intro p
    exact checked p
  | normal out pruned pending effect live normal frame retained =>
    have hf : g.first_damage_step = false := (effect_frames effect).2.2.1.symm.trans normal
    have checked := normal_preserves effect life phase hf (growth effect)
    intro p
    rw [frame]
    exact checked p
  | early out pruned pending effect live first frame retained =>
    have hf : g.first_damage_step = true := (effect_frames effect).2.2.1.symm.trans first
    have checked := early_preserves effect life phase hf (snapshot hf) (growth effect)
    intro p
    rw [frame]
    exact checked p

@[step] theorem advance (g : Game) (domain : AdvancedResolve.Domain g)
    (life : AdvancedClock.LifeValid g) (phase : g.phase = .Damage)
    (snapshot : g.first_damage_step = true → g.early_participants.val ≠ [])
    (blocks : AdvancedBudget.blockersCount g g.combat.length ≤ 40)
    (allocations : ∀ c ∈ g.combat.val,
      c.assigned_player.val + CombatAllocation.total c.assigned.val ≤ 5) :
    Game.advance_damage g ⦃ r => Transition g r ∧ Valid r ⦄ := by
  apply WP.spec_mono (InteractionCombatAdvance.advance g domain allocations)
  intro r hr
  exact ⟨hr, preserves g r domain life phase snapshot blocks allocations hr⟩

/-- Closing post-damage priority preserves the credit while exposing a distinct
    end-combat window, rather than jumping into the next main phase. -/
@[step] theorem after_damage (g : Game) (h : Valid g)
    (point : g.priority_point = some .AfterDamage) :
    Game.advance_priority_window g ⦃ r => Valid r ⦄ := by
  rw [InteractionBoundaries.after_damage g point, WP.spec_ok]
  intro p
  have hp := h p
  simpa only [seatAt, ceiling, point, opened] using hp

@[step] theorem end_combat (g : Game) (h : Valid g)
    (point : g.priority_point = some .EndCombat) :
    Game.advance_priority_window g ⦃ r => Valid r ∧ AdvancedClock.LifeValid r ⦄ := by
  rw [InteractionBoundaries.end_combat g point]
  simp only [Game.finish_combat, WP.spec_ok]
  constructor <;> intro p
  all_goals
    have hp := h p
    simpa only [seatAt, ceiling, point, AdvancedClock.ceiling, allowance] using hp

/-- The first-step response window retains exactly the old pending-normal-step
    reserve. Clearing that window therefore supplies the resolver's life input. -/
theorem after_first_ready (g : Game) (h : Valid g)
    (point : g.priority_point = some .AfterFirstDamage) :
    AdvancedClock.LifeValid {g with priority_point := none} := by
  intro p
  have hp := h p
  simpa only [seatAt, ceiling, point, AdvancedClock.ceiling] using hp

@[step] theorem after_damage_pass (g : Game) (h : Valid g)
    (point : g.priority_point = some .AfterDamage) (actions : alloc.vec.Vec Action)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (member : Action.Pass ∈ actions.val) (holder : g.priority.holder = g.actor)
    (passed : g.priority.passed = true) (empty : g.stack.length = 0) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Valid r.2 ⦄ := by
  apply InteractionPass.advances g actions (fun r => Valid r) live menu member holder passed empty
  intro pool zero
  apply after_damage
  · intro p
    have hp := h p
    simpa only [Valid, ceiling, seatAt, AdvancedClock.ceiling] using hp
  · exact point

@[step] theorem end_combat_pass (g : Game) (h : Valid g)
    (point : g.priority_point = some .EndCombat) (actions : alloc.vec.Vec Action)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (member : Action.Pass ∈ actions.val) (holder : g.priority.holder = g.actor)
    (passed : g.priority.passed = true) (empty : g.stack.length = 0) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Valid r.2 ∧ AdvancedClock.LifeValid r.2 ⦄ := by
  apply InteractionPass.advances g actions (fun r => Valid r ∧ AdvancedClock.LifeValid r)
    live menu member holder passed empty
  intro pool zero
  apply end_combat
  · intro p
    have hp := h p
    simpa only [Valid, ceiling, seatAt, AdvancedClock.ceiling] using hp
  · exact point

def abstractCeiling (s : TwoDeck.State) : Nat :=
  match s.priorityPoint with
  | some .afterDamage | some .endCombat => 20 + 400 * (s.turn - 1) + 400
  | _ => TwoDeck.lifeCeiling s

def AbstractValid (s : TwoDeck.State) : Prop :=
  ∀ p, (s.seats p).life ≤ abstractCeiling s

theorem ceiling_abstract (g : Game) : ceiling g = abstractCeiling (TwoDeck.abstract g) := by
  cases hp : g.priority_point with
  | none => simpa [ceiling, abstractCeiling, TwoDeck.abstract, hp] using AdvancedClock.ceiling_abstract g
  | some point =>
    cases point <;> simp [ceiling, abstractCeiling, TwoDeck.abstract, hp,
      TwoDeck.priorityPoint, AdvancedClock.ceiling_abstract, TwoDeck.lifeCeiling, TwoDeck.combatAllowance]

theorem abstract_valid (g : Game) : AbstractValid (TwoDeck.abstract g) ↔ Valid g := by
  unfold AbstractValid Valid
  rw [← ceiling_abstract]
  constructor
  · intro h p; cases p
    · exact h .one
    · exact h .two
  · intro h p; cases p
    · exact h .One
    · exact h .Two

end InteractionCombatClock
