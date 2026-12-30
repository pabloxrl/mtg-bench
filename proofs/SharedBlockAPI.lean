import SharedBlockMenu
import SharedCombatLookup
import CombatAPI

open Aeneas Aeneas.Std mtg_engine
namespace SharedBlockAPI
open SharedBlockMenu OpeningActions OpeningRound OpeningTransition DeploymentAPI

structure BlockDomain (g : Game) : Prop where
  flying : SharedFlyingLegality.Domain g
  point : g.priority_point = none
  phase : g.phase = .Block
  outcome : g.outcome = none
  board_bound : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.length ≤ 240
  board_cards : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val,
    p.card.val < 60
  combat_bound : g.combat.length ≤ 240
  blockers_bound : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240 ∧ c.assigned.length ≤ 240
  triggers_empty : g.triggers.pending.val = []

def blockMenu (g : Game) :=
  blocks (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val g.combat.val (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val ++ [.FinishBlocks, .Concede]

@[step] theorem block_domain_menu (g : Game) (h : BlockDomain g) :
    Game.legal_actions g ⦃ r => r.val = blockMenu g ⦄ :=
  block_menu g h.flying h.outcome h.triggers_empty h.phase h.point h.combat_bound h.board_bound h.board_cards

/-- Damage waits until both players pass the blocker-response window. -/
theorem finish_blocks (g : Game) (h : BlockDomain g) :
    Game.apply g g.actor .FinishBlocks ⦃ r => r.1 = .Ok () ∧
      r.2 = {g with actor := g.active, priority_point := some .AfterBlockers, priority := ⟨g.active, g.active, false⟩} ⦄ := by
  unfold Game.apply
  simp only [h.outcome, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, OpeningAPI.player_ne, ne_eq, not_true_eq_false, decide_false, bind_ok]
  step with block_domain_menu g h
  rw [contains_refines]
  have hm : Action.FinishBlocks ∈ v.val := by simp [v_post, blockMenu]
  simp only [alloc.vec.Vec.deref, Slice.from_val, hm, decide_true, ↓reduceIte, bind_ok]
  rw [Foundation.player_index_refines]
  simp [Game.open_priority, interaction.PriorityWindow.new, h.outcome, TriggerPlacement.empty_actor_eq _ h.triggers_empty]

/-- Multiple blockers append to the same attacker, each with a fresh zero allocation. -/
theorem block (g : Game) (h : BlockDomain g) (blocker attacker : U8)
    (hm : Action.Block blocker attacker ∈ blockMenu g) :
    Game.apply g g.actor (.Block blocker attacker) ⦃ r => r.1 = .Ok () ∧
      ∃ (n : Usize) (c : Combat) (blockers : alloc.vec.Vec U8) (assigned : alloc.vec.Vec U16)
        (combat : alloc.vec.Vec Combat),
        n.val < g.combat.val.length ∧ g.combat.val[n.val]? = some c ∧ c.attacker = attacker ∧
        blockers.val = c.blockers.val ++ [blocker] ∧ assigned.val = c.assigned.val ++ [0#u16] ∧
        combat.val = g.combat.val.set n.val {c with blockers, assigned, blocked := true} ∧
        r.2 = {g with combat} ⦄ := by
  have hex : ∃ c ∈ g.combat.val, c.attacker = attacker := by
    have hm' : Action.Block blocker attacker ∈ blocks (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val g.combat.val (seat g).board.val := by
      simpa [blockMenu] using hm
    exact ((block_mem _ _ _ _ _).mp hm').2.2
  unfold Game.apply
  simp only [h.outcome, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, OpeningAPI.player_ne, ne_eq, not_true_eq_false, decide_false, bind_ok]
  step with block_domain_menu g h
  rw [contains_refines]
  have hmem : Action.Block blocker attacker ∈ v.val := by rw [v_post]; exact hm
  simp only [alloc.vec.Vec.deref, Slice.from_val, hmem, decide_true, ↓reduceIte, bind_ok,
    player_index_exact]
  step with SharedCombatLookup.combat_index g attacker h.combat_bound hex as ⟨n, hn, hnid⟩
  step as ⟨c, back, hc, hback⟩
  have hbounds := h.blockers_bound c (by rw [hc]; exact List.getElem_mem _)
  step
  step
  simp only [Option.isNone_none, ↓reduceIte, TriggerPlacement.empty_actor_eq _ h.triggers_empty, bind_ok, WP.spec_ok, true_and]
  refine ⟨n, c, v1, v2, back {c with blockers := v1, assigned := v2, blocked := true},
    hn, ?_, ?_, v1_post, v2_post, ?_, rfl⟩
  · simp [hn, hc]
  · simpa [List.getElem?_eq_getElem hn, hc] using hnid
  · simp [hback]

theorem block_illegal (g : Game) (h : BlockDomain g) (a : Action)
    (ha : a ∉ blockMenu g) :
    Game.apply g g.actor a ⦃ r => r.1 = .Err (.IllegalAction a g.phase) ∧ r.2 = g ⦄ := by
  unfold Game.apply
  simp only [h.outcome, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, OpeningAPI.player_ne, ne_eq, not_true_eq_false, decide_false, bind_ok]
  step with block_domain_menu g h
  rw [contains_refines]
  simp [alloc.vec.Vec.deref, v_post, ha]


#print axioms block
#print axioms finish_blocks
end SharedBlockAPI
