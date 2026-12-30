import TurnCombat
import TurnOpening

open Aeneas Aeneas.Std mtg_engine
namespace TurnBounds
open TurnPreserve OpeningActions

/-- The conservative eighty-card potential bounds live turns by 81 after
    drawing, with one additional pending-draw state during upkeep. -/
theorem turn_bound {decks g} (h : Inv decks g) :
    g.turn.val ≤ 82 ∧ (g.outcome = none → g.priority_point ≠ some .Upkeep → g.turn.val ≤ 81) := by
  have hd := h.draws
  unfold TurnState.DrawBudget at hd
  constructor
  · split_ifs at hd <;> change _ + _ + g.turn.val ≤ _ at hd <;> omega
  · intro ho no_upkeep
    cases point : g.priority_point with
    | none =>
      simp [TwoDeck.abstract,ho,point] at hd
      omega
    | some window =>
      cases window <;> simp_all [TwoDeck.abstract,ho,point,TwoDeck.priorityPoint] <;> omega

theorem card_bounds {decks g} (h : Inv decks g) :
    g.next_id.val ≤ 80 ∧ ∀ p,
      (TurnCleanup.seatAt g p).hand.length ≤ 40 ∧
      (TurnCleanup.seatAt g p).library.length ≤ 40 ∧
      (TurnCleanup.seatAt g p).graveyard.length ≤ 40 ∧
      (TurnCleanup.seatAt g p).board.length ≤ 40 := by
  refine ⟨h.valid.2.2.2.1,?_⟩
  intro p
  have hs := h.valid.1 (TwoDeck.player p)
  have hb := And.intro hs.2.2.1 (And.intro hs.2.2.2.1 (And.intro hs.2.2.2.2.1 hs.2.2.2.2.2.1))
  simpa [TwoDeck.abstract,TwoDeck.seat,TurnCleanup.seatAt,InteractionCleanup.seatAt] using hb

/-- Neither a pass nor any deployment/combat action is a cleanup choice.
    Every in-range card index is offered, so the caller chooses what to discard. -/
theorem mandatory_discard {decks g} (h : Inv decks g) (hp : g.phase = .Cleanup)
    (ho : g.outcome = none) (point : g.priority_point = none) :
    Game.legal_actions g ⦃ r =>
      Action.Pass ∉ r.val ∧
      (∀ a ∈ r.val, a = .Concede ∨ ∃ i, a = .Discard i ∧
        i.val < (DeploymentAPI.seat g).hand.length) ∧
      (∀ i : Usize, i.val < (DeploymentAPI.seat g).hand.length → .Discard i ∈ r.val) ⦄ := by
  have hh := (card_bounds h).2 g.actor |>.1
  apply WP.spec_mono (TurnMenus.discard_menu_spec g hp ho point hh h.triggers_empty)
  intro r hr
  rw [DeploymentAPI.seat_at] at hr
  have hn : (DeploymentAPI.seat g).hand.length ≤ 40 := by simpa [TurnCleanup.seatAt,InteractionCleanup.seatAt] using hh
  rw [hr]
  refine ⟨?_,?_,?_⟩
  · simp [TurnMenus.discards]
  · intro a ha
    simp only [List.mem_append,List.mem_singleton] at ha
    rcases ha with ha | ha
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      have hil := List.mem_range.mp hi
      exact Or.inr ⟨index i,rfl,by rw [DeploymentMenus.index_nat i (by omega)]; exact hil⟩
    · exact Or.inl ha
  · intro i hi
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨i.val,List.mem_range.mpr hi,by simp⟩

theorem pass_bounded {decks g} (h : Inv decks g) (hp : g.phase = .Main2) (point : g.priority_point = none) (ho : g.outcome = none)
    (passed : g.priority.passed = true) (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ∧
      r.2.turn.val ≤ 82 ∧ (r.2.outcome = none → r.2.priority_point ≠ some .Upkeep → r.2.turn.val ≤ 81) ⦄ := by
  apply WP.spec_mono (TurnPass.pass_main2 h hp point ho passed empty)
  rintro ⟨result,r⟩ ⟨hok,hi,_⟩
  exact ⟨hok,hi,turn_bound hi⟩

theorem discard_bounded {decks g} (h : Inv decks g) (hp : g.phase = .Cleanup) (point : g.priority_point = none)
    (holder : g.priority.holder = g.active) (ho : g.outcome = none)
    (i : Usize) (hi : i.val < (DeploymentAPI.seat g).hand.length) :
    Game.apply g g.actor (.Discard i) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ∧
      r.2.turn.val ≤ 82 ∧ (r.2.outcome = none → r.2.priority_point ≠ some .Upkeep → r.2.turn.val ≤ 81) ⦄ := by
  apply WP.spec_mono (TurnDiscard.discard h hp point holder ho i hi)
  rintro ⟨result,r⟩ ⟨hok,hinv⟩
  exact ⟨hok,hinv,turn_bound hinv⟩

end TurnBounds
