import CombatBlockInvariant

namespace CombatState
open TwoDeck DeploymentState

def enterAttack (s : State) : State :=
  {s with
    phase := .attack, actor := s.active, priorityPoint := some .beginningCombat,
    priorityHolder := s.active, priorityPassed := false}

theorem enter_attack_valid {decks s} (h : Valid decks s)
    (hp : s.phase = .main1) (ho : s.outcome = none) : Valid decks (enterAttack s) := by
  unfold Valid at h ⊢
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,priority,empty,stacked,h15,h16,h17,h18,h19,h20,h21⟩
  have hc : s.combat = [] := h16 (Or.inl hp)
  have settled := (h14 (by simp [hp]) (by simp [hp])).1
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,?_,h10,h11,?_,?_,?_,priority,?_,stacked,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp_all [enterAttack]
end CombatState

open Aeneas Aeneas.Std mtg_engine
namespace CombatInvariant
open DeploymentAPI OpeningActions OpeningTransition

def EnterEffect (g r : Game) : Prop :=
  ∃ pool : interaction.ManaPool, InteractionMana.amounts pool = List.replicate 6 0 ∧
    r = {g with
      phase := .Attack, actor := g.active, priority_point := some .BeginningCombat,
      mana := Array.repeat 2#usize pool, priority := ⟨g.active,g.active,false⟩}

/-- The empty-stack second pass opens beginning-combat priority and empties
    pools. The first pass remains a separate decision for the other player. -/
theorem enter_attack (g : Game) (d : DeploymentAPI.Domain g) (hp : g.phase = .Main1)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ EnterEffect g r.2 ⦄ := by
  obtain ⟨actions,actual,order⟩ := InteractionEffects.exact_result _ _ (domain_menu g d)
  have member : Action.Pass ∈ actions.val := by
    rw [order]
    exact (domain_membership g d _).mpr ⟨Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),rfl⟩
  refine InteractionPass.advances g actions (EnterEffect g) d.outcome actual member d.holder passed
    (by simp [alloc.vec.Vec.length,empty]) ?_ ?_
  · intro pool zero
    rw [InteractionBoundaries.main_one
      {g with actor := g.active, mana := Array.repeat 2#usize pool, priority := {g.priority with holder := g.priority.active, passed := false}}
      d.point hp, WP.spec_ok]
    exact ⟨pool,zero,rfl⟩
  · rintro r ⟨pool,zero,rfl⟩
    exact d.triggers_empty

theorem enter_attack_valid {decks g} (h : Inv decks g)
    (hp : g.phase = .Main1) (point : g.priority_point = none) (ho : g.outcome = none)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (enter_attack g (DeploymentInvariant.domain h (Or.inl hp) point ho) hp passed empty)
  rintro ⟨result,g'⟩ ⟨ok,pool,zero,rfl⟩
  have priority : g.priority.active = g.active := by
    have he := h.valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    change TwoDeck.player g.priority.active = TwoDeck.player g.active at he
    cases a : g.priority.active <;> cases b : g.active <;> simp_all [TwoDeck.player]
  have base : TwoDeck.Valid decks (TwoDeck.abstract {g with mana := Array.repeat 2#usize pool}) := h.valid
  have valid := CombatState.enter_attack_valid base (by simp [TwoDeck.abstract,TwoDeck.phase,hp])
    (by simp [TwoDeck.abstract,ho])
  refine ⟨ok,?_,h.budget,?_,SpellResourceAllocation.seats_eq _ _ h.resources rfl,h.triggers_empty,h.plain,h.legacy⟩
  · simpa [TwoDeck.abstract,CombatState.enterAttack,TwoDeck.phase,TwoDeck.priorityPoint,priority] using valid
  · simpa [TwoDeck.LifeClock, TwoDeck.abstract, TwoDeck.lifeCeiling,
      TwoDeck.combatAllowance, TwoDeck.phase, TwoDeck.priorityPoint, hp,point] using h.clock

end CombatInvariant
