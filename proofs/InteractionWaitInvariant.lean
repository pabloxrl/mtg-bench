import DeploymentInvariant
import TurnFrames
import InterfaceMenu

open Aeneas Aeneas.Std mtg_engine
namespace InteractionWaitInvariant

/-- The first pass transfers decision ownership without changing zones or time. -/
def waiting (s : TwoDeck.State) : TwoDeck.State :=
  {s with
    actor := TwoDeck.other s.actor, priorityHolder := TwoDeck.other s.actor,
    priorityPassed := true}

theorem valid {decks s} (h : TwoDeck.Valid decks s)
    (phase : s.phase ≠ .mulligan ∧ s.phase ≠ .bottom ∧ s.phase ≠ .cleanup)
    (priority : s.priorityPoint.isSome = true ∨ s.phase = .main1 ∨ s.phase = .main2)
    (live : s.outcome = none) : TwoDeck.Valid decks (waiting s) := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,?_,h10,h11,?_,?_,?_,h15,h16,h17,h18,h19,h20,h21,h22,h23,?_⟩
  · simp [waiting,phase.1,phase.2.1]
  · simp [waiting,phase.1]
  · simp [waiting,phase.2.1]
  · intro hm hb
    refine ⟨(h14 hm hb).1,?_⟩
    simp [waiting,priority]
  · simpa only [waiting,live] using h24

theorem abstract_waiting (g : Game) :
    TwoDeck.abstract {g with
      actor := InteractionPriority.other g.actor,
      priority := {g.priority with holder := InteractionPriority.other g.actor, passed := true}} =
      waiting (TwoDeck.abstract g) := by
  cases h : g.actor <;> simp [TwoDeck.abstract,waiting,h,InteractionPriority.other,TwoDeck.other,TwoDeck.player]

/-- The actual first-pass frame preserves structural validity and clocks. -/
theorem preserves_state {decks g} (h : DeploymentInvariant.Inv decks g)
    (phase : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none) :
    DeploymentInvariant.Inv decks {g with
      actor := InteractionPriority.other g.actor,
      priority := {g.priority with holder := InteractionPriority.other g.actor, passed := true}} := by
  constructor
  · rw [abstract_waiting]
    apply valid h.valid
    · cases hp : g.phase <;> simp_all [TwoDeck.abstract, TwoDeck.phase]
    · cases hp : g.phase <;> cases hw : g.priority_point <;>
        simp_all [InteractionInvariant.HasPriority, TwoDeck.abstract, TwoDeck.phase]
    · simp [TwoDeck.abstract,live]
  · simpa only [abstract_waiting,waiting,DeploymentState.Budget,DeploymentState.used] using h.budget
  · simpa only [abstract_waiting,waiting,TwoDeck.LifeClock,TwoDeck.lifeCeiling,TwoDeck.combatAllowance] using h.clock
  · exact SpellResourceAllocation.seats_eq _ _ h.resources rfl
  · exact h.triggers_empty
  · exact h.plain
  · exact h.legacy

/-- The first pass also preserves the pending draw budget. -/
theorem preserves {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none) :
    TurnPreserve.Inv decks {g with
      actor := InteractionPriority.other g.actor,
      priority := {g.priority with holder := InteractionPriority.other g.actor, passed := true}} := by
  refine ⟨preserves_state h.toInv phase priority live,?_,SpellBoardTypes.seats_eq _ _ h.permanents rfl⟩
  simpa only [abstract_waiting,waiting,TurnState.DrawBudget] using h.draws

set_option maxHeartbeats 1000000 in
theorem holder {decks g} (h : DeploymentInvariant.Inv decks g)
    (phase : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup)
    (priority : InteractionInvariant.HasPriority g) : g.priority.holder = g.actor := by
  have has : (TwoDeck.abstract g).priorityPoint.isSome = true ∨
      (TwoDeck.abstract g).phase = .main1 ∨ (TwoDeck.abstract g).phase = .main2 := by
    cases hp : g.phase <;> cases hw : g.priority_point <;>
      simp_all [InteractionInvariant.HasPriority, TwoDeck.abstract, TwoDeck.phase]
  rcases h.valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,owner,_⟩
  have he := (owner
    (by cases hp : g.phase <;> simp_all [TwoDeck.abstract,TwoDeck.phase])
    (by cases hp : g.phase <;> simp_all [TwoDeck.abstract,TwoDeck.phase])).2
  simp only [has,↓reduceIte] at he
  change TwoDeck.player g.actor = TwoDeck.player g.priority.holder at he
  cases ha : g.actor <;> cases hb : g.priority.holder <;> simp_all [TwoDeck.player]

theorem pass_member (g : Game) (live : g.outcome = none)
    (priority : InteractionInvariant.HasPriority g) (actions : List Action)
    (menu : InterfaceMenu.Menu g actions) : Action.Pass ∈ actions := by
  unfold InterfaceMenu.Menu at menu
  simp only [live,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at menu
  cases point : g.priority_point with
  | some window =>
    simp only [point,Option.isSome_some,↓reduceIte] at menu
    rw [menu]
    simp [SpellGameMenu.priority]
  | none =>
    have hp : g.phase = .Main1 ∨ g.phase = .Main2 := by
      simpa [InteractionInvariant.HasPriority,point] using priority
    rcases hp with hp | hp
    all_goals
      simp only [point,Option.isSome_none,Bool.false_eq_true,↓reduceIte,hp] at menu
      rw [menu]
      simp [DeploymentMenus.menu,SpellMainMenu.menu]

@[step] theorem passes {decks g} (h : TurnPreserve.Inv decks g)
    (phase : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (first : g.priority.passed = false) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ TurnPreserve.Inv decks r.2 ∧
      r.2 = {g with
        actor := InteractionPriority.other g.actor,
        priority := {g.priority with holder := InteractionPriority.other g.actor, passed := true}} ⦄ := by
  obtain ⟨actions,menu,hm⟩ := InterfaceClone.returns (InterfaceMenu.total h.toInv)
  rw [InteractionPass.waiting g actions live menu (pass_member g live priority actions.val hm)
    (holder h.toInv phase priority) first, WP.spec_ok]
  exact ⟨rfl,preserves h phase priority live,rfl⟩

@[step] theorem passes_state {decks g} (h : DeploymentInvariant.Inv decks g)
    (phase : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom ∧ g.phase ≠ .Cleanup)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (first : g.priority.passed = false) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ DeploymentInvariant.Inv decks r.2 ∧
      r.2 = {g with
        actor := InteractionPriority.other g.actor,
        priority := {g.priority with holder := InteractionPriority.other g.actor, passed := true}} ⦄ := by
  obtain ⟨actions,menu,hm⟩ := InterfaceClone.returns (InterfaceMenu.total h)
  rw [InteractionPass.waiting g actions live menu (pass_member g live priority actions.val hm)
    (holder h phase priority) first, WP.spec_ok]
  exact ⟨rfl,preserves_state h phase priority live,rfl⟩

end InteractionWaitInvariant
