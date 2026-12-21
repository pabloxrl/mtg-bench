import InteractionWaitInvariant
import InteractionEndCombatState

open Aeneas Aeneas.Std mtg_engine
namespace InteractionEndCombat

def ended (g : Game) (pool : interaction.ManaPool) : Game :=
  {g with
    actor := g.active, priority_point := some .EndCombat,
    priority := ⟨g.active,g.active,false⟩, mana := Array.repeat 2#usize pool}

def finished (g : Game) (pool : interaction.ManaPool) : Game :=
  {g with
    actor := g.active, phase := .Main2, priority_point := none,
    priority := ⟨g.active,g.active,false⟩, mana := Array.repeat 2#usize pool,
    combat := alloc.vec.Vec.new Combat, first_damage_step := false,
    early_participants := alloc.vec.Vec.new U8}

theorem active {decks g} (h : DeploymentInvariant.Inv decks g) :
    g.priority.active = g.active := by
  have same := h.valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  change TwoDeck.player g.priority.active = TwoDeck.player g.active at same
  cases ha : g.priority.active <;> cases hb : g.active <;> simp_all [TwoDeck.player]

@[step] theorem after_damage {decks g} (h : DeploymentInvariant.Inv decks g)
    (phase : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup)
    (point : g.priority_point = some .AfterDamage) (live : g.outcome = none)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧
      ∃ pool, InteractionMana.amounts pool = List.replicate 6 0 ∧ r.2 = ended g pool ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  obtain ⟨actions,menu,members⟩ := InterfaceClone.returns (InterfaceMenu.total h)
  apply InteractionPass.advances g actions (fun r => ∃ pool,
    InteractionMana.amounts pool = List.replicate 6 0 ∧ r = ended g pool) live menu
    (InteractionWaitInvariant.pass_member g live priority actions.val members)
    (InteractionWaitInvariant.holder h phase priority) passed (by simp [alloc.vec.Vec.length,empty])
  intro pool zero
  simp only [Game.advance_priority_window,point,Game.open_priority,
    InteractionPriority.new_refines,bind_ok,WP.spec_ok]
  exact ⟨pool,zero,rfl⟩

@[step] theorem end_combat {decks g} (h : DeploymentInvariant.Inv decks g)
    (phase : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup)
    (point : g.priority_point = some .EndCombat) (live : g.outcome = none)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧
      ∃ pool, InteractionMana.amounts pool = List.replicate 6 0 ∧ r.2 = finished g pool ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  obtain ⟨actions,menu,members⟩ := InterfaceClone.returns (InterfaceMenu.total h)
  apply InteractionPass.advances g actions (fun r => ∃ pool,
    InteractionMana.amounts pool = List.replicate 6 0 ∧ r = finished g pool) live menu
    (InteractionWaitInvariant.pass_member g live priority actions.val members)
    (InteractionWaitInvariant.holder h phase priority) passed (by simp [alloc.vec.Vec.length,empty])
  intro pool zero
  simp only [Game.advance_priority_window,point,Game.finish_combat,bind_ok,WP.spec_ok]
  refine ⟨pool,zero,?_⟩
  simp [finished,active h]

theorem ended_preserves {decks g} (h : DeploymentInvariant.Inv decks g)
    (phase : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup)
    (point : g.priority_point = some .AfterDamage) (live : g.outcome = none)
    (pool : interaction.ManaPool) : DeploymentInvariant.Inv decks (ended g pool) := by
  constructor
  · change TwoDeck.Valid decks (InteractionEndCombatState.endCombat (TwoDeck.abstract g))
    apply InteractionEndCombatState.end_valid h.valid
    · cases hp : g.phase <;> simp_all [TwoDeck.abstract,TwoDeck.phase]
    · simp [TwoDeck.abstract,TwoDeck.priorityPoint,point]
    · simp [TwoDeck.abstract,live]
  · exact h.budget
  · change TwoDeck.LifeClock (InteractionEndCombatState.endCombat (TwoDeck.abstract g))
    exact InteractionEndCombatState.end_clock h.clock (by simp [TwoDeck.abstract,TwoDeck.priorityPoint,point])
  · exact SpellResourceAllocation.seats_eq _ _ h.resources rfl

theorem finished_preserves {decks g} (h : DeploymentInvariant.Inv decks g)
    (phase : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup)
    (point : g.priority_point = some .EndCombat) (live : g.outcome = none)
    (empty : g.stack.val = []) (pool : interaction.ManaPool) :
    DeploymentInvariant.Inv decks (finished g pool) := by
  constructor
  · change TwoDeck.Valid decks (InteractionEndCombatState.finished (TwoDeck.abstract g))
    apply InteractionEndCombatState.finish_valid h.valid
    · cases hp : g.phase <;> simp_all [TwoDeck.abstract,TwoDeck.phase]
    · simp [TwoDeck.abstract,empty]
    · simp [TwoDeck.abstract,live]
  · exact h.budget
  · change TwoDeck.LifeClock (InteractionEndCombatState.finished (TwoDeck.abstract g))
    exact InteractionEndCombatState.finish_clock h.clock (by simp [TwoDeck.abstract,TwoDeck.priorityPoint,point])
  · exact SpellResourceAllocation.seats_eq _ _ h.resources rfl

end InteractionEndCombat
