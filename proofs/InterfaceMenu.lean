import InterfaceClone
import TurnAPI
import CombatAssignInvariant

open Aeneas Aeneas.Std mtg_engine
namespace InterfaceMenu

/-- The phase rules, independently specified by the opening, deployment,
    combat and cleanup models. List order is part of the interface contract. -/
def Menu (g : Game) (actions : List Action) : Prop :=
  if g.outcome.isSome then actions = [] else
  match g.phase with
  | .Mulligan => actions = if (TwoDeck.atPlayer g.mulligans (TwoDeck.player g.actor)).val < 7
      then [.Keep, .Mulligan, .Concede] else [.Keep, .Concede]
  | .Bottom => actions = OpeningActions.bottoms (DeploymentAPI.seat g).hand.length ++ [.Concede]
  | .Main1 | .Main2 => actions = DeploymentMenus.menu g
  | .Attack => actions = CombatAPI.attackMenu g
  | .Block => actions = CombatAPI.blockMenu g
  | .Damage => CombatAssignMenu.Menu g actions
  | .Cleanup => actions = TurnMenus.discards (DeploymentAPI.seat g).hand.length ++ [.Concede]

theorem total {decks g} (h : DeploymentInvariant.Inv decks g) :
    Game.legal_actions g ⦃ r => Menu g r.val ⦄ := by
  cases ho : g.outcome with
  | some o =>
    rw [TurnAPI.terminal_menu g (by simp [ho])]
    simp [Menu,ho,alloc.vec.Vec.new]
  | none =>
    have hh : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).hand.length ≤ 40 := by
      simpa [TwoDeck.abstract,TwoDeck.seat] using (h.valid.1 (TwoDeck.player g.actor)).2.2.1
    cases hp : g.phase with
    | Mulligan =>
      apply WP.spec_mono (OpeningActions.mulligan_menu_spec g hp ho)
      intro r hr
      simpa [Menu,ho,hp] using hr
    | Bottom =>
      have hb : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).hand.length ≤ 7 := by
        have hv := h.valid
        rcases hv with ⟨_,_,_,_,_,_,_,_,h9,h10,_,_,_,_,_,_,_,_,_,_,_⟩
        have hc := (h9 (by simp [TwoDeck.abstract,TwoDeck.phase,hp])).2.2 (TwoDeck.player g.actor)
        have hm := h10 (TwoDeck.player g.actor)
        simp only [TwoDeck.abstract,TwoDeck.seat,List.length_map] at hc hm
        change (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).hand.val.length ≤ 7
        omega
      apply WP.spec_mono (OpeningActions.bottom_menu_spec g hp ho hb)
      intro r hr
      simpa [Menu,ho,hp,DeploymentAPI.seat_at] using hr
    | Main1 =>
      apply WP.spec_mono (DeploymentAPI.domain_menu g (DeploymentInvariant.domain h (Or.inl hp) ho))
      intro r hr; simpa [Menu,ho,hp] using hr
    | Main2 =>
      apply WP.spec_mono (DeploymentAPI.domain_menu g (DeploymentInvariant.domain h (Or.inr hp) ho))
      intro r hr; simpa [Menu,ho,hp] using hr
    | Attack =>
      apply WP.spec_mono (CombatAPI.attack_domain_menu g (CombatInvariant.attack_domain h hp ho))
      intro r hr; simpa [Menu,ho,hp] using hr
    | Block =>
      apply WP.spec_mono (CombatAPI.block_domain_menu g (CombatInvariant.block_domain h hp ho))
      intro r hr; simpa [Menu,ho,hp] using hr
    | Damage =>
      apply WP.spec_mono (CombatAssignMenu.menu g (CombatSnapshot.domain h) hp ho)
      intro r hr; simpa [Menu,ho,hp] using hr
    | Cleanup =>
      apply WP.spec_mono (TurnMenus.discard_menu_spec g hp ho hh)
      intro r hr; simpa [Menu,ho,hp,DeploymentAPI.seat_at] using hr

/-- Rejection frames the actual complete Rust state, including RNG. -/
theorem rejected {decks g} (h : DeploymentInvariant.Inv decks g)
    (ho : g.outcome = none) (a : Action)
    (ha : ∀ actions, Menu g actions → a ∉ actions) :
    Game.apply g g.actor a ⦃ r => r.1 = .Err (.IllegalAction a g.phase) ∧ r.2 = g ⦄ := by
  unfold Game.apply
  simp only [ho,core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,
    ↓reduceIte,OpeningAPI.player_ne,ne_eq,not_true_eq_false,decide_false,bind_ok]
  step with total h as ⟨actions,hm⟩
  rw [OpeningActions.contains_refines]
  simp [alloc.vec.Vec.deref,ha actions.val hm]

end InterfaceMenu
