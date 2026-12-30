import SharedGameMenu
import SharedLandMenu
import InteractionMainMenu

open Aeneas Aeneas.Std mtg_engine
namespace SharedMainMenu
open OpeningActions OpeningTransition InteractionActivation InteractionMainMenu

/-- The explicit mana choices are appended without removing or hiding the
    separately enumerated spell/payment/target choices. -/
@[step] theorem append_mana (actions mana : alloc.vec.Vec Action)
    (hm : mana.length ≤ 240) (hcap : actions.length + mana.length < Usize.max) :
    Game.decision_actions_loop2 actions mana 0#usize ⦃ r => r.val = actions.val ++ mana.val ⦄ := by
  unfold Game.decision_actions_loop2
  apply loop.spec_decr_nat
    (fun x => mana.length - x.2.val)
    (fun x => x.2.val ≤ mana.length ∧ x.1.val = actions.val ++ mana.val.take x.2.val)
  · rintro ⟨current, i⟩ ⟨hi, he⟩
    dsimp only at hi he
    have bound : current.length ≤ actions.length + i.val := by
      change current.val.length ≤ actions.val.length + i.val
      rw [he]
      simp
    unfold Game.decision_actions_loop2.body
    by_cases hlt : i < alloc.vec.Vec.len mana
    · have hidx : i.val < mana.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨a, ha⟩
      rw [clone_action]
      simp only [bind_ok]
      step as ⟨out, hout⟩
      step as ⟨next, hn⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hout, he, ha, hn, List.take_succ, List.getElem?_eq_getElem hidx]
      simp [List.append_assoc]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hn : i.val = mana.length := by scalar_tac
      simpa [hn] using he
  · simp

theorem land_safe (g : Game) (played : Bool) (hand : List cards.Card) (n : Nat) (a : Action)
    (h : a ∈ SharedLandMenu.menu played hand n) : SharedActionFilter.Safe g a := by
  simp only [SharedLandMenu.menu,List.mem_flatMap] at h
  obtain ⟨i,hi,h⟩ := h
  unfold SharedLandMenu.choice at h
  split at h <;> try simp_all
  simp_all [SharedActionFilter.Safe]


noncomputable def menu (g : Game) : List Action :=
  (((if InteractionGameCastMenu.sorcery g then
    SharedLandMenu.menu g.land_played (seat g).hand.val (seat g).hand.length else []) ++
  SharedGameMenu.casts g).filter (SharedActionFilter.legal g)) ++
  (seat g).board.val.flatMap (SharedActivatedOuter.sourceActions g (pool g) (InteractionTargetPool.targets g)) ++
  InteractionManaMenu.menu (pool g) (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val ++
  [.Pass, .Concede]

@[step] theorem finish_order (g : Game) (initial : alloc.vec.Vec Action)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 240)
    (hc : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 60)
    (unique : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val,
      ∀ q ∈ g.seats[i.val].board.val, p.id = q.id → p = q)
    (ha : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.length ≤ 240)
    (hac : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val, p.card.val < 60)
    (hh : (seat g).hand.length ≤ 40) (hhand : ∀ c ∈ (seat g).hand.val, c.val < 60)
    (hi : initial.length ≤ 40)
    (hsafe : ∀ a ∈ initial.val, SharedActionFilter.Safe g a) :
    (do
      let casts ← Game.add_spell_actions g initial
      let activated ← activated.Game.add_activation_actions g casts
      let mana ← Game.mana_actions g
      let combined ← Game.decision_actions_loop2 activated mana 0#usize
      let passed ← alloc.vec.Vec.push combined Action.Pass
      alloc.vec.Vec.push passed Action.Concede) ⦃ r =>
      r.length ≤ 1075983642 ∧ r.val = ((initial.val ++ SharedGameMenu.casts g).filter (SharedActionFilter.legal g)) ++
        (seat g).board.val.flatMap (SharedActivatedOuter.sourceActions g (pool g) (InteractionTargetPool.targets g)) ++
  InteractionManaMenu.menu (pool g) (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val ++
        [.Pass, .Concede] ⦄ := by
  step with SharedGameMenu.actions_order g initial hb hc unique hh hhand (by scalar_tac) hsafe
    as ⟨casts, hcasts, hmcasts⟩
  step with SharedActivatedOuter.game_refines g casts hb hc ⟨hb,hc,unique⟩ (by scalar_tac)
    as ⟨activated,hactivatedb,hactivated⟩
  step with SharedManaMenu.game_catalog_refines g ha hac as ⟨mana, hmana⟩
  have hmb : mana.length ≤ 240 := by
    change mana.val.length ≤ 240
    rw [hmana]
    exact (InteractionManaMenu.menu_bound _ _).trans ha
  step with append_mana activated mana hmb (by scalar_tac) as ⟨combined, hcombined⟩
  have hcombinedb : combined.length ≤ 1075983640 := by
    change combined.val.length ≤ 1075983640
    rw [hcombined, List.length_append]
    change activated.length + mana.length ≤ 1075983640
    omega
  step as ⟨passed, hpassed⟩
  have hpassedb : passed.length ≤ 1075983641 := by
    change passed.val.length ≤ 1075983641
    rw [hpassed, List.length_append, List.length_singleton]
    change combined.length + 1 ≤ 1075983641
    omega
  step as ⟨result, hresult⟩
  constructor
  · change result.val.length ≤ 1075983642
    rw [hresult, List.length_append, List.length_singleton]
    change passed.length + 1 ≤ 1075983642
    omega
  · simp [hresult, hpassed, hcombined, hactivated, hmcasts, hmana, pool, List.append_assoc]

@[step] theorem decision_order (g : Game)
    (phase : g.phase = .Main1 ∨ g.phase = .Main2) (point : g.priority_point = none)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 240)
    (hc : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 60)
    (unique : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val,
      ∀ q ∈ g.seats[i.val].board.val, p.id = q.id → p = q)
    (ha : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.length ≤ 240)
    (hac : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val, p.card.val < 60)
    (hh : (seat g).hand.length ≤ 40) (hhand : ∀ c ∈ (seat g).hand.val, c.val < 60) :
    Game.decision_actions g ⦃ r => r.length ≤ 1075983642 ∧ r.val = menu g ⦄ := by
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
      | step with SharedLandMenu.scan_catalog g.land_played (seat g) hh hhand as ⟨lands, hlands⟩
      | step with SharedLandMenu.scan_second_catalog g.land_played (seat g) hh hhand as ⟨lands, hlands⟩
      have landbound : lands.length ≤ 40 := by
        change lands.val.length ≤ 40
        rw [hlands]
        exact (SharedLandMenu.menu_bound _ _ _).trans hh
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
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 240)
    (hc : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 60)
    (unique : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val,
      ∀ q ∈ g.seats[i.val].board.val, p.id = q.id → p = q)
    (ha : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.length ≤ 240)
    (hac : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val, p.card.val < 60)
    (hh : (seat g).hand.length ≤ 40) (hhand : ∀ c ∈ (seat g).hand.val, c.val < 60) :
    Game.legal_actions g ⦃ r => r.length ≤ 1075983642 ∧ r.val = menu g ⦄ := by
  simp only [Game.legal_actions, live, point, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, TriggerPlacement.empty_actor_eq _ empty, bind_ok]
  exact decision_order g phase point hb hc unique ha hac hh hhand

#print axioms legal_order
end SharedMainMenu
