import CombatBlockInvariant

namespace CombatState
open TwoDeck DeploymentState

theorem enter_attack_valid {decks s} (h : Valid decks s)
    (hp : s.phase = .main1) (ho : s.outcome = none) : Valid decks {s with phase := .attack} := by
  unfold Valid at h ⊢
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21⟩
  have hc : s.combat = [] := h16 (Or.inl hp)
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,by simp,h10,h11,by simp,by simp,?_,
    by simp,by simp,h17,h18,?_,by simp,?_⟩
  · simpa [hp] using h14
  · simp [hc]
  · simpa [ho] using h21
end CombatState

open Aeneas Aeneas.Std mtg_engine
namespace CombatInvariant
open DeploymentAPI OpeningActions OpeningTransition

theorem enter_attack (g : Game) (d : DeploymentAPI.Domain g) (hp : g.phase = .Main1) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ r.2 = {g with phase := .Attack} ⦄ := by
  unfold Game.apply
  simp only [d.outcome, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, OpeningAPI.player_ne, ne_eq, not_true_eq_false, decide_false, bind_ok]
  step with DeploymentAPI.domain_menu g d
  rw [contains_refines]
  have hm : Action.Pass ∈ v.val := by simp [v_post, DeploymentMenus.menu]
  simp [alloc.vec.Vec.deref, hm, player_index_exact, hp,
    Phase.Insts.CoreCmpPartialEqPhase.eq, Phase.read_discriminant]

theorem enter_attack_valid {decks g} (h : Inv decks g)
    (hp : g.phase = .Main1) (ho : g.outcome = none) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (enter_attack g (DeploymentInvariant.domain h (Or.inl hp) ho) hp)
  rintro ⟨result, g'⟩ ⟨hr, rfl⟩
  refine ⟨hr, ?_, h.budget, ?_⟩
  · apply CombatState.enter_attack_valid h.valid
    · simp [TwoDeck.abstract, TwoDeck.phase, hp]
    · simp [TwoDeck.abstract, ho]
  · simpa [TwoDeck.LifeClock, TwoDeck.abstract, TwoDeck.lifeCeiling,
      TwoDeck.combatAllowance, TwoDeck.phase, hp] using h.clock

end CombatInvariant
