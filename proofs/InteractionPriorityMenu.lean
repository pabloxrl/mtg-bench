import InteractionMainMenu
import InteractionInvariant

open Aeneas Aeneas.Std mtg_engine
namespace InteractionPriorityMenu
open InteractionActivation

/-- One complete menu specification covers main phases and explicit priority
    windows. In a non-main priority window, sorcery timing disables land plays. -/
@[step] theorem legal (g : Game) (live : g.outcome = none)
    (empty : g.triggers.pending.val = [])
    (priority : InteractionInvariant.HasPriority g)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 40)
    (hc : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 34)
    (ha : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.length ≤ 40)
    (hac : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val, p.card.val < 34)
    (hh : (seat g).hand.length ≤ 40) (hhand : ∀ c ∈ (seat g).hand.val, c.val < 37) :
    Game.legal_actions g ⦃ r => r.length ≤ 17423442 ∧
      ∀ action, action ∈ r.val ↔ InteractionMainMenu.Member g action ⦄ := by
  cases point : g.priority_point with
  | none =>
    have phase : g.phase = .Main1 ∨ g.phase = .Main2 := by
      simpa [InteractionInvariant.HasPriority, point] using priority
    exact InteractionMainMenu.legal g live empty phase point hb hc ha hac hh hhand
  | some window =>
    simp only [Game.legal_actions, live, point, core.option.Option.is_some,
      Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte,
      TriggerPlacement.empty_actor_eq _ empty, bind_ok]
    apply WP.spec_mono (InteractionGameCastMenu.priority_actions_refines g hb hc ha hac hh hhand)
    intro r hr
    refine ⟨by omega, ?_⟩
    intro action
    have choices := hr.2 action
    have no_sorcery : InteractionGameCastMenu.sorcery g = false := by
      simp [InteractionGameCastMenu.sorcery, point]
    simp only [InteractionMainMenu.Member, no_sorcery, Bool.false_eq_true, false_and, false_or]
    rw [choices]
    simp only [no_sorcery]
    tauto

end InteractionPriorityMenu
