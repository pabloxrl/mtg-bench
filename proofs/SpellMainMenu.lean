import SpellGameMenu
import InteractionMainMenu

open Aeneas Aeneas.Std mtg_engine
namespace SpellMainMenu
open OpeningActions OpeningTransition InteractionActivation InteractionMainMenu

noncomputable def menu (g : Game) : List Action :=
  (((if InteractionGameCastMenu.sorcery g then
    InteractionLandMenu.menu g.land_played (seat g).hand.val (seat g).hand.length else []) ++
  InteractionGameOrder.casts g).filter (SpellActionFilter.legal g)) ++
  (seat g).board.val.flatMap (ActivatedOuter.sourceActions g (pool g) (InteractionTargetPool.targets g)) ++
  InteractionManaMenu.menu (pool g) (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val ++
  [.Pass, .Concede]

@[step] theorem finish_order (g : Game) (initial : alloc.vec.Vec Action)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 40)
    (hc : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 52)
    (unique : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val,
      ∀ q ∈ g.seats[i.val].board.val, p.id = q.id → p = q)
    (ha : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.length ≤ 40)
    (hac : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val, p.card.val < 52)
    (hh : (seat g).hand.length ≤ 40) (hhand : ∀ c ∈ (seat g).hand.val, c.val < 52)
    (hi : initial.length ≤ 40)
    (hsafe : ∀ a ∈ initial.val, SpellActionFilter.Safe g a) :
    (do
      let casts ← Game.add_spell_actions g initial
      let activated ← activated.Game.add_activation_actions g casts
      let mana ← Game.mana_actions g
      let combined ← Game.decision_actions_loop2 activated mana 0#usize
      let passed ← alloc.vec.Vec.push combined Action.Pass
      alloc.vec.Vec.push passed Action.Concede) ⦃ r =>
      r.length ≤ 417423442 ∧ r.val = ((initial.val ++ InteractionGameOrder.casts g).filter (SpellActionFilter.legal g)) ++
        (seat g).board.val.flatMap (ActivatedOuter.sourceActions g (pool g) (InteractionTargetPool.targets g)) ++
  InteractionManaMenu.menu (pool g) (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val ++
        [.Pass, .Concede] ⦄ := by
  step with SpellGameMenu.actions_order g initial hb hc unique hh hhand (by scalar_tac) hsafe
    as ⟨casts, hcasts, hmcasts⟩
  step with ActivatedOuter.game_refines g casts hb hc ⟨hb,hc,unique⟩ (by scalar_tac)
    as ⟨activated,hactivatedb,hactivated⟩
  step with InteractionManaMenu.game_catalog_refines g ha hac as ⟨mana, hmana⟩
  have hmb : mana.length ≤ 40 := by
    change mana.val.length ≤ 40
    rw [hmana]
    exact (InteractionManaMenu.menu_bound _ _).trans ha
  step with append_mana activated mana hmb (by scalar_tac) as ⟨combined, hcombined⟩
  have hcombinedb : combined.length ≤ 417423440 := by
    change combined.val.length ≤ 417423440
    rw [hcombined, List.length_append]
    change activated.length + mana.length ≤ 417423440
    omega
  step as ⟨passed, hpassed⟩
  have hpassedb : passed.length ≤ 417423441 := by
    change passed.val.length ≤ 417423441
    rw [hpassed, List.length_append, List.length_singleton]
    change combined.length + 1 ≤ 417423441
    omega
  step as ⟨result, hresult⟩
  constructor
  · change result.val.length ≤ 417423442
    rw [hresult, List.length_append, List.length_singleton]
    change passed.length + 1 ≤ 417423442
    omega
  · simp [hresult, hpassed, hcombined, hactivated, hmcasts, hmana, pool, List.append_assoc]

@[step] theorem decision_order (g : Game)
    (phase : g.phase = .Main1 ∨ g.phase = .Main2) (point : g.priority_point = none)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 40)
    (hc : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 52)
    (unique : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val,
      ∀ q ∈ g.seats[i.val].board.val, p.id = q.id → p = q)
    (ha : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.length ≤ 40)
    (hac : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val, p.card.val < 52)
    (hh : (seat g).hand.length ≤ 40) (hhand : ∀ c ∈ (seat g).hand.val, c.val < 52) :
    Game.decision_actions g ⦃ r => r.length ≤ 417423442 ∧ r.val = menu g ⦄ := by
  unfold Game.decision_actions
  rw [player_index_exact]
  simp only [bind_ok]
  have ai := actor_index_bound g.actor
  step as ⟨s, hs⟩
  have he : s = seat g := hs
  rw [he]
  rcases phase with hp | hp
  all_goals
    simp only [hp, alloc.vec.Vec.is_empty, bind_ok, InteractionPriority.timing_refines,
      append_eq3, append_eq8, append_eq9]
    have timing : (InteractionPriority.same g.actor g.priority.holder &&
      InteractionPriority.same g.actor g.priority.active && decide (g.stack.length = 0) && true) =
      InteractionGameCastMenu.sorcery g := by
      simp [InteractionGameCastMenu.sorcery, point, hp, InteractionPriority.main]
    simp only [InteractionPriority.main]
    simp only [timing]
    by_cases allowed : InteractionGameCastMenu.sorcery g = true
    · simp only [allowed, ↓reduceIte]
      first
      | step with InteractionLandMenu.scan_catalog g.land_played (seat g) hh hhand as ⟨lands, hlands⟩
      | step with InteractionLandMenu.scan_second_catalog g.land_played (seat g) hh hhand as ⟨lands, hlands⟩
      have landbound : lands.length ≤ 40 := by
        change lands.val.length ≤ 40
        rw [hlands]
        exact (InteractionLandMenu.menu_bound _ _ _).trans hh
      apply WP.spec_mono (finish_order g lands hb hc unique ha hac hh hhand landbound
        (fun a ha => land_safe g _ _ _ a (by simpa only [hlands] using ha)))
      intro r hr
      simpa [menu, allowed, hlands] using hr
    · simp only [allowed, ↓reduceIte]
      apply WP.spec_mono (finish_order g (alloc.vec.Vec.new Action) hb hc unique ha hac hh hhand (by simp) (by simp [alloc.vec.Vec.new]))
      intro r hr
      simpa [menu, allowed, alloc.vec.Vec.new] using hr

@[step] theorem legal_order (g : Game) (live : g.outcome = none)
    (empty : g.triggers.pending.val = [])
    (phase : g.phase = .Main1 ∨ g.phase = .Main2) (point : g.priority_point = none)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 40)
    (hc : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 52)
    (unique : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val,
      ∀ q ∈ g.seats[i.val].board.val, p.id = q.id → p = q)
    (ha : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.length ≤ 40)
    (hac : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val, p.card.val < 52)
    (hh : (seat g).hand.length ≤ 40) (hhand : ∀ c ∈ (seat g).hand.val, c.val < 52) :
    Game.legal_actions g ⦃ r => r.length ≤ 417423442 ∧ r.val = menu g ⦄ := by
  simp only [Game.legal_actions, live, point, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, TriggerPlacement.empty_actor_eq _ empty, bind_ok]
  exact decision_order g phase point hb hc unique ha hac hh hhand

#print axioms legal_order
end SpellMainMenu
