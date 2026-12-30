import TurnAPI
import CombatAssignInvariant

open Aeneas Aeneas.Std mtg_engine
namespace TurnOutcomes
open DeploymentInvariant OpeningActions OpeningTransition

theorem priority_concede {decks g} (h : Inv decks g) (ho : g.outcome = none)
    (priority : InteractionInvariant.HasPriority g) :
    Game.legal_actions g ⦃ r => Action.Concede ∈ r.val ⦄ := by
  have boards : ∀ p, (TwoDeck.atPlayer g.seats p).board.length ≤ 40 := by
    intro p
    simpa [TwoDeck.abstract,TwoDeck.seat] using (h.valid.1 p).2.2.2.2.2.1
  have cards : ∀ player, ∀ p ∈ (TwoDeck.atPlayer g.seats player).board.val, p.card.val < 52 := by
    intro player p hp
    exact ((h.valid.1 player).2.2.2.2.2.2 _ (List.mem_map.mpr ⟨p,hp,rfl⟩)).1
  apply WP.spec_mono (SpellLegalMenu.legal g ho h.triggers_empty priority
    (fun i => by fin_cases i; exact boards .one; exact boards .two)
    (fun i => by fin_cases i; exact cards .one; exact cards .two)
    (by intro i p hp q hq same
        fin_cases i
        · exact CombatInvariant.board_id_unique h .One p q hp hq same
        · exact CombatInvariant.board_id_unique h .Two p q hp hq same)
    (by simpa only [InteractionInventory.actor_seat] using boards (TwoDeck.player g.actor))
    (by simpa only [InteractionInventory.actor_seat] using cards (TwoDeck.player g.actor)) ?_ ?_)
  · intro r hr
    rw [hr.2]
    simp [SpellLegalMenu.menu,SpellGameMenu.priority,SpellMainMenu.menu]
    split <;> simp
  · simpa [TwoDeck.abstract,TwoDeck.seat,DeploymentAPI.activation_seat,DeploymentAPI.seat_at] using
      (h.valid.1 (TwoDeck.player g.actor)).2.2.1
  · intro c member
    apply DeploymentInvariant.hand_registered h (TwoDeck.player g.actor) c.val
    exact List.mem_map.mpr ⟨c,by simpa [DeploymentAPI.activation_seat,DeploymentAPI.seat_at] using member,rfl⟩

theorem menu_concede {decks g} (h : Inv decks g) (ho : g.outcome = none) :
    Game.legal_actions g ⦃ r => Action.Concede ∈ r.val ⦄ := by
  have hh : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).hand.length ≤ 40 := by
    simpa [TwoDeck.abstract,TwoDeck.seat] using (h.valid.1 (TwoDeck.player g.actor)).2.2.1
  cases point : g.priority_point with
  | some window => exact priority_concede h ho (Or.inl (by simp [point]))
  | none =>
    cases hp : g.phase with
    | Mulligan =>
      apply WP.spec_mono (mulligan_menu_spec g hp ho point h.triggers_empty)
      intro r hr
      rw [hr]; split <;> simp
    | Bottom =>
      have hb : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).hand.length ≤ 7 := by
        have hv := h.valid
        rcases hv with ⟨_,_,_,_,_,_,_,_,h9,h10,_,_,_,_,_,_,_,_,_,_,_⟩
        have hc := (h9 (by simp [TwoDeck.abstract,TwoDeck.phase,hp])).2.2 (TwoDeck.player g.actor)
        have hm := h10 (TwoDeck.player g.actor)
        simp only [TwoDeck.abstract,TwoDeck.seat,List.length_map] at hc hm
        change (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).hand.val.length ≤ 7
        omega
      apply WP.spec_mono (bottom_menu_spec g hp ho point hb h.triggers_empty)
      intro r hr; simp [hr]
    | Main1 => exact priority_concede h ho (Or.inr (Or.inl hp))
    | Main2 => exact priority_concede h ho (Or.inr (Or.inr hp))
    | Attack =>
      apply WP.spec_mono (CombatAPI.attack_domain_menu g (CombatInvariant.attack_domain h hp point ho))
      intro r hr; simp [hr,CombatAPI.attackMenu]
    | Block =>
      apply WP.spec_mono (CombatAPI.block_domain_menu g (CombatInvariant.block_domain h hp point ho))
      intro r hr; simp [hr,CombatAPI.blockMenu]
    | Damage =>
      apply WP.spec_mono (CombatAssignMenu.menu g (CombatSnapshot.domain h) hp ho point h.triggers_empty)
      intro r hr
      rcases hr with ⟨_,hr⟩ | ⟨i,c,_,_,hr⟩ <;> simp [hr,AdvancedMenus.choices]
    | Cleanup =>
      apply WP.spec_mono (TurnMenus.discard_menu_spec g hp ho point hh h.triggers_empty)
      intro r hr; simp [hr]

theorem concede {decks g} (h : Inv decks g) (ho : g.outcome = none) :
    Game.apply g g.actor .Concede ⦃ r => r.1 = .Ok () ∧
      r.2 = {g with outcome := some {winner := Foundation.other g.actor, reason := .Concession}} ⦄ := by
  unfold Game.apply
  simp only [ho,core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,
    ↓reduceIte,OpeningAPI.player_ne,ne_eq,not_true_eq_false,decide_false,bind_ok]
  step with menu_concede h ho as ⟨menu,hm⟩
  rw [contains_refines]
  simp [alloc.vec.Vec.deref,hm,player_index_exact,Foundation.player_other_refines]
  cases g.actor <;> rfl

theorem concession_valid {decks g} (h : Inv decks g) (ho : g.outcome = none) :
    Inv decks {g with outcome := some {winner := Foundation.other g.actor, reason := .Concession}} := by
  refine ⟨?_,h.budget,h.clock,SpellResourceAllocation.seats_eq _ _ h.resources rfl,h.triggers_empty,h.plain,h.legacy⟩
  have hv := h.valid
  unfold TwoDeck.Valid at hv ⊢
  rcases hv with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,?_⟩
  simp only [TwoDeck.abstract,ho,Option.map_none] at h24
  cases ha : g.actor <;> simpa [TwoDeck.abstract,TwoDeck.player,TwoDeck.loss,
    TwoDeck.other,Foundation.other,ha] using h24

theorem concede_preserves {decks g} (h : Inv decks g) (ho : g.outcome = none) :
    Game.apply g g.actor .Concede ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ∧
      r.2.outcome = some {winner := Foundation.other g.actor, reason := .Concession} ⦄ := by
  apply WP.spec_mono (concede h ho)
  rintro ⟨result,g'⟩ ⟨hr,rfl⟩
  exact ⟨hr,concession_valid h ho,rfl⟩

/-- Signed rules life and saturated remaining life select the same lethal
    outcome; while positive the numerical totals also agree. -/
theorem signed_life (life damage : U16) :
    ∃ r, mtg_engine.mtg_kernel.lose_life life damage = .ok r ∧
      (r.val = 0 ↔ (life.val : Int) - (damage.val : Int) ≤ 0) ∧
      (0 < r.val → (r.val : Int) = (life.val : Int) - (damage.val : Int)) := by
  obtain ⟨r,hr,hval⟩ := Foundation.engine_life_refines life damage
  refine ⟨r,hr,?_,?_⟩ <;> simp only [MtgSpec.loseLife] at hval <;> omega

theorem outcome_exact (g : Game) : Game.impl.outcome g = .ok g.outcome := rfl

/-- The rules outcome type has no EOF, decision-limit or game-rule-draw case. -/
theorem loss_cases (loss : Loss) : loss = .Life ∨ loss = .EmptyLibrary ∨ loss = .Concession := by
  cases loss <;> simp

end TurnOutcomes
