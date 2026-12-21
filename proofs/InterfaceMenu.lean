import InterfaceClone
import TurnAPI
import CombatAssignInvariant

open Aeneas Aeneas.Std mtg_engine
namespace InterfaceMenu

/-- The phase rules, independently specified by the opening, deployment,
    combat and cleanup models. List order is part of the interface contract. -/
noncomputable def Menu (g : Game) (actions : List Action) : Prop :=
  if g.outcome.isSome then actions = [] else
  if g.priority_point.isSome then actions = SpellGameMenu.priority g else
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
    have boards : ∀ p, (TwoDeck.atPlayer g.seats p).board.length ≤ 40 := by
      intro p
      simpa [TwoDeck.abstract, TwoDeck.seat] using (h.valid.1 p).2.2.2.2.2.1
    have cards : ∀ player, ∀ p ∈ (TwoDeck.atPlayer g.seats player).board.val, p.card.val < 46 := by
      intro player p hp
      exact ((h.valid.1 player).2.2.2.2.2.2 (TwoDeck.permanent p) (List.mem_map.mpr ⟨p,hp,rfl⟩)).1
    cases point : g.priority_point with
    | some window =>
      simp only [Game.legal_actions,ho,point,core.option.Option.is_some,
        Option.isSome_none,Option.isSome_some,Bool.false_eq_true,↓reduceIte]
      apply WP.spec_mono (SpellGameMenu.priority_order g
        (by intro i; fin_cases i; exact boards .one; exact boards .two)
        (by intro i; fin_cases i; exact cards .one; exact cards .two)
        (by intro i p hp q hq same
            fin_cases i
            · exact CombatInvariant.board_id_unique h .One p q hp hq same
            · exact CombatInvariant.board_id_unique h .Two p q hp hq same)
        (by simpa only [InteractionInventory.actor_seat] using boards (TwoDeck.player g.actor))
        (by simpa only [InteractionInventory.actor_seat] using cards (TwoDeck.player g.actor))
        (by cases ha : g.actor <;> simpa [InteractionActivation.seat,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,ha] using hh)
        (by intro c hc; exact DeploymentState.hand_supported (h.valid.1 (TwoDeck.player g.actor))
              (List.mem_map.mpr ⟨c,by cases ha : g.actor <;> simpa [InteractionActivation.seat,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,ha] using hc,rfl⟩)))
      intro r hr
      simpa [Menu,ho,point] using hr.2
    | none =>
     cases hp : g.phase with
     | Mulligan =>
       apply WP.spec_mono (OpeningActions.mulligan_menu_spec g hp ho point)
       intro r hr
       simpa [Menu,ho,hp,point] using hr
     | Bottom =>
       have hb : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).hand.length ≤ 7 := by
         have hv := h.valid
         rcases hv with ⟨_,_,_,_,_,_,_,_,h9,h10,_,_,_,_,_,_,_,_,_,_,_⟩
         have hc := (h9 (by simp [TwoDeck.abstract,TwoDeck.phase,hp])).2.2 (TwoDeck.player g.actor)
         have hm := h10 (TwoDeck.player g.actor)
         simp only [TwoDeck.abstract,TwoDeck.seat,List.length_map] at hc hm
         change (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).hand.val.length ≤ 7
         omega
       apply WP.spec_mono (OpeningActions.bottom_menu_spec g hp ho point hb)
       intro r hr
       simpa [Menu,ho,hp,point,DeploymentAPI.seat_at] using hr
     | Main1 =>
       apply WP.spec_mono (DeploymentAPI.domain_menu g (DeploymentInvariant.domain h (Or.inl hp) point ho))
       intro r hr; simpa [Menu,ho,hp,point] using hr
     | Main2 =>
       apply WP.spec_mono (DeploymentAPI.domain_menu g (DeploymentInvariant.domain h (Or.inr hp) point ho))
       intro r hr; simpa [Menu,ho,hp,point] using hr
     | Attack =>
       apply WP.spec_mono (CombatAPI.attack_domain_menu g (CombatInvariant.attack_domain h hp point ho))
       intro r hr; simpa [Menu,ho,hp,point] using hr
     | Block =>
       apply WP.spec_mono (CombatAPI.block_domain_menu g (CombatInvariant.block_domain h hp point ho))
       intro r hr; simpa [Menu,ho,hp,point] using hr
     | Damage =>
       apply WP.spec_mono (CombatAssignMenu.menu g (CombatSnapshot.domain h) hp ho point)
       intro r hr; simpa [Menu,ho,hp,point] using hr
     | Cleanup =>
       apply WP.spec_mono (TurnMenus.discard_menu_spec g hp ho point hh)
       intro r hr; simpa [Menu,ho,hp,point,DeploymentAPI.seat_at] using hr

/-- The independent ordered menu specifies one list in every state. -/
theorem unique {g a b} (ha : Menu g a) (hb : Menu g b) : a = b := by
  cases outcome : g.outcome <;> cases point : g.priority_point <;> cases phase : g.phase <;>
    simp only [Menu,outcome,point,phase,Option.isSome_none,Option.isSome_some,
      Bool.false_eq_true,↓reduceIte] at ha hb
  all_goals first | exact ha.trans hb.symm | exact CombatAssignMenu.unique ha hb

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
