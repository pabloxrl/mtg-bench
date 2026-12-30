import InteractionLandMenu
import TriggerMenu

open Aeneas Aeneas.Std mtg_engine
namespace InteractionMainMenu
open OpeningActions OpeningTransition InteractionActivation

theorem clone_action (a : Action) : Action.Insts.CoreCloneClone.clone a = .ok a := by
  cases a <;> simp [Action.Insts.CoreCloneClone.clone,
    interaction.ManaPool.Insts.CoreCloneClone.clone, Targets.Insts.CoreCloneClone.clone, lift]

/-- The explicit mana choices are appended without removing or hiding the
    separately enumerated spell/payment/target choices. -/
@[step] theorem append_mana (actions mana : alloc.vec.Vec Action)
    (hm : mana.length ≤ 40) (hcap : actions.length + mana.length < Usize.max) :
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

@[step] theorem append_mana3 (actions mana : alloc.vec.Vec Action)
    (hm : mana.length ≤ 40) (hcap : actions.length + mana.length < Usize.max) :
    Game.decision_actions_loop3 actions mana 0#usize ⦃ r => r.val = actions.val ++ mana.val ⦄ := by
  simpa only [Game.decision_actions_loop3, Game.decision_actions_loop2,
    Game.decision_actions_loop3.body, Game.decision_actions_loop2.body] using append_mana actions mana hm hcap

@[step] theorem append_mana8 (actions mana : alloc.vec.Vec Action)
    (hm : mana.length ≤ 40) (hcap : actions.length + mana.length < Usize.max) :
    Game.decision_actions_loop8 actions mana 0#usize ⦃ r => r.val = actions.val ++ mana.val ⦄ := by
  simpa only [Game.decision_actions_loop8, Game.decision_actions_loop2,
    Game.decision_actions_loop8.body, Game.decision_actions_loop2.body] using append_mana actions mana hm hcap

@[step] theorem append_mana9 (actions mana : alloc.vec.Vec Action)
    (hm : mana.length ≤ 40) (hcap : actions.length + mana.length < Usize.max) :
    Game.decision_actions_loop9 actions mana 0#usize ⦃ r => r.val = actions.val ++ mana.val ⦄ := by
  simpa only [Game.decision_actions_loop9, Game.decision_actions_loop2,
    Game.decision_actions_loop9.body, Game.decision_actions_loop2.body] using append_mana actions mana hm hcap

theorem land_safe (g : Game) (played : Bool) (hand : List cards.Card) (n : Nat) (a : Action)
    (h : a ∈ InteractionLandMenu.menu played hand n) : SpellActionFilter.Safe g a := by
  simp only [InteractionLandMenu.menu,List.mem_flatMap] at h
  obtain ⟨i,hi,h⟩ := h
  unfold InteractionLandMenu.choice at h
  split at h <;> try simp_all
  simp_all [SpellActionFilter.Safe]

@[step] theorem finish_menu (g : Game) (initial : alloc.vec.Vec Action)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 40)
    (hc : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 34)
    (ha : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.length ≤ 40)
    (hac : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val, p.card.val < 34)
    (hh : (seat g).hand.length ≤ 40) (hhand : ∀ c ∈ (seat g).hand.val, c.val < 37)
    (hi : initial.length ≤ 40)
    (hsafe : ∀ a ∈ initial.val, SpellActionFilter.Safe g a) :
    (do
      let casts ← Game.add_spell_actions g initial
      let casts ← activated.Game.add_activation_actions g casts
      let mana ← Game.mana_actions g
      let combined ← Game.decision_actions_loop2 casts mana 0#usize
      let passed ← alloc.vec.Vec.push combined Action.Pass
      alloc.vec.Vec.push passed Action.Concede) ⦃ r =>
      r.length ≤ 17423442 ∧ ∀ action, action ∈ r.val ↔
        action ∈ initial.val ∨
        InteractionHandCastMenu.HandAction (seat g).hand.val (pool g) (InteractionGameCastMenu.sorcery g)
          (InteractionTargetPool.targets g) (seat g).hand.length action ∨
        action ∈ InteractionManaMenu.menu (pool g) (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val ∨
        action = Action.Pass ∨ action = Action.Concede ⦄ := by
  step with InteractionGameCastMenu.spell_actions_refines g initial hb hc hh hhand (by scalar_tac) hsafe
    as ⟨casts, hcasts, hmcasts⟩
  step with ActivatedAbsent.unchanged g casts hb
    (by intro i p hp; have h := hc i p hp; omega) as ⟨same,hsame⟩
  subst same
  step with InteractionManaMenu.game_refines g ha hac as ⟨mana, hmana⟩
  have hmb : mana.length ≤ 40 := by
    change mana.val.length ≤ 40
    rw [hmana]
    exact (InteractionManaMenu.menu_bound _ _).trans ha
  step with append_mana casts mana hmb (by scalar_tac) as ⟨combined, hcombined⟩
  have hcombinedb : combined.length ≤ 17423440 := by
    change combined.val.length ≤ 17423440
    rw [hcombined, List.length_append]
    change casts.length + mana.length ≤ 17423440
    omega
  step as ⟨passed, hpassed⟩
  have hpassedb : passed.length ≤ 17423441 := by
    change passed.val.length ≤ 17423441
    rw [hpassed, List.length_append, List.length_singleton]
    change combined.length + 1 ≤ 17423441
    omega
  step as ⟨result, hresult⟩
  constructor
  · change result.val.length ≤ 17423442
    rw [hresult, List.length_append, List.length_singleton]
    change passed.length + 1 ≤ 17423442
    omega
  · intro action
    simp only [hresult, hpassed, hcombined, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, hmcasts, hmana]
    tauto

theorem append_eq3 (a m : alloc.vec.Vec Action) (i : Usize) :
    Game.decision_actions_loop3 a m i = Game.decision_actions_loop2 a m i := by rfl
theorem append_eq8 (a m : alloc.vec.Vec Action) (i : Usize) :
    Game.decision_actions_loop8 a m i = Game.decision_actions_loop2 a m i := by rfl
theorem append_eq9 (a m : alloc.vec.Vec Action) (i : Usize) :
    Game.decision_actions_loop9 a m i = Game.decision_actions_loop2 a m i := by rfl

def Member (g : Game) (action : Action) : Prop :=
  (InteractionGameCastMenu.sorcery g = true ∧
    action ∈ InteractionLandMenu.menu g.land_played (seat g).hand.val (seat g).hand.length) ∨
  InteractionHandCastMenu.HandAction (seat g).hand.val (pool g) (InteractionGameCastMenu.sorcery g)
    (InteractionTargetPool.targets g) (seat g).hand.length action ∨
  action ∈ InteractionManaMenu.menu (pool g) (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val ∨
  action = Action.Pass ∨ action = Action.Concede

@[step] theorem decision (g : Game)
    (phase : g.phase = .Main1 ∨ g.phase = .Main2) (point : g.priority_point = none)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 40)
    (hc : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 34)
    (ha : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.length ≤ 40)
    (hac : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val, p.card.val < 34)
    (hh : (seat g).hand.length ≤ 40) (hhand : ∀ c ∈ (seat g).hand.val, c.val < 37) :
    Game.decision_actions g ⦃ r => r.length ≤ 17423442 ∧ ∀ action, action ∈ r.val ↔ Member g action ⦄ := by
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
      | step with InteractionLandMenu.scan g.land_played (seat g) hh hhand as ⟨lands, hlands⟩
      | step with InteractionLandMenu.scan_second g.land_played (seat g) hh hhand as ⟨lands, hlands⟩
      have landbound : lands.length ≤ 40 := by
        change lands.val.length ≤ 40
        rw [hlands]
        exact (InteractionLandMenu.menu_bound _ _ _).trans hh
      apply WP.spec_mono (finish_menu g lands hb hc ha hac hh hhand landbound
        (fun a ha => land_safe g _ _ _ a (by simpa only [hlands] using ha)))
      intro r hr
      refine ⟨hr.1, ?_⟩
      intro action
      simpa only [Member, allowed, true_and, hlands] using hr.2 action
    · simp only [allowed, ↓reduceIte]
      apply WP.spec_mono (finish_menu g (alloc.vec.Vec.new Action) hb hc ha hac hh hhand (by simp) (by simp [alloc.vec.Vec.new]))
      intro r hr
      refine ⟨hr.1, ?_⟩
      intro action
      simpa [Member, allowed] using hr.2 action

@[step] theorem legal (g : Game) (live : g.outcome = none)
    (empty : g.triggers.pending.val = [])
    (phase : g.phase = .Main1 ∨ g.phase = .Main2) (point : g.priority_point = none)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 40)
    (hc : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 34)
    (ha : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.length ≤ 40)
    (hac : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val, p.card.val < 34)
    (hh : (seat g).hand.length ≤ 40) (hhand : ∀ c ∈ (seat g).hand.val, c.val < 37) :
    Game.legal_actions g ⦃ r => r.length ≤ 17423442 ∧ ∀ action, action ∈ r.val ↔ Member g action ⦄ := by
  simp only [Game.legal_actions, live, point, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, TriggerPlacement.empty_actor_eq _ empty, bind_ok]
  exact decision g phase point hb hc ha hac hh hhand

theorem no_land_cast (hand : List cards.Card) (pool : interaction.ManaPool)
    (timing : Bool) (targets : List Target) (count : Nat) (i : Usize) :
    ¬InteractionHandCastMenu.HandAction hand pool timing targets count (.PlayLand i) := by
  rintro ⟨index, hb, hi, eligible, pay, payable, member⟩
  unfold InteractionCardCastMenu.cardChoices at member
  cases hab : (Mana.facts hand[index.val]!).ability <;> simp only [hab] at member
  all_goals
    simp [InteractionSpellCastMenu.casts, InteractionTargetMenu.choices,
      InteractionTargetMenu.seconds] at member
  all_goals try (split at member)
  all_goals try (split_ifs at member)
  all_goals simp_all [InteractionTargetMenu.choices, InteractionTargetMenu.seconds]

theorem no_land_mana (pool : interaction.ManaPool) (board : List Permanent) (i : Usize) :
    Action.PlayLand i ∉ InteractionManaMenu.menu pool board := by
  simp only [InteractionManaMenu.menu, List.mem_flatMap, not_exists, not_and]
  intro p hp
  split <;> simp

theorem land_member (g : Game) (i : Usize) (hh : (seat g).hand.length ≤ 40)
    (hm : Member g (.PlayLand i)) :
    InteractionGameCastMenu.sorcery g = true ∧
      ∃ c, (seat g).hand.val[i.val]? = some c ∧ InteractionLandMenu.land c = true ∧ g.land_played = false := by
  rcases hm with lands | cast | mana | pass | concede
  · exact ⟨lands.1, InteractionLandMenu.selected g.land_played (seat g).hand.val i hh lands.2⟩
  · exact False.elim (no_land_cast _ _ _ _ _ i cast)
  · exact False.elim (no_land_mana _ _ i mana)
  · cases pass
  · cases concede

/-- The selected land is proven to be a supported permanent from the actual
    deciding player's legal menu, not a separately supplied card-type premise. -/
theorem chosen_land (g : Game) (live : g.outcome = none)
    (phase : g.phase = .Main1 ∨ g.phase = .Main2) (point : g.priority_point = none)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 40)
    (hc : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 34)
    (ha : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.length ≤ 40)
    (hac : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val, p.card.val < 34)
    (hh : (seat g).hand.length ≤ 40) (hhand : ∀ c ∈ (seat g).hand.val, c.val < 37)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions)
    (i : Usize) (hm : Action.PlayLand i ∈ actions.val) :
    InteractionGameCastMenu.sorcery g = true ∧ g.land_played = false ∧
      ∃ c, (seat g).hand.val[i.val]? = some c ∧ c.val < 34 := by
  have empty := TriggerMenu.ordinary_empty g actions (.PlayLand i) live menu hm
    (by simp [TriggerMenu.PlacementChoice])
  have checked := legal g live empty phase point hb hc ha hac hh hhand
  rw [menu, WP.spec_ok] at checked
  obtain ⟨timing, c, selected, island, unused⟩ := land_member g i hh ((checked.2 _).mp hm)
  exact ⟨timing, unused, c, selected,
    InteractionLandMenu.permanent_card c (hhand c (List.mem_of_getElem? selected)) island⟩

end InteractionMainMenu
