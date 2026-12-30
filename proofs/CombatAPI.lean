import CombatMenus
import CombatLookup
import DeploymentAPI

open Aeneas Aeneas.Std mtg_engine

namespace CombatAPI
open CombatMenus OpeningActions OpeningRound OpeningTransition DeploymentAPI

structure AttackDomain (g : Game) : Prop where
  combat_bound : g.combat.length ≤ 40
  point : g.priority_point = none
  phase : g.phase = .Attack
  outcome : g.outcome = none
  board_bound : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.length ≤ 40
  board_cards : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val,
    p.card.val < 52
  triggers_empty : g.triggers.pending.val = []

def attackMenu (g : Game) :=
  attacks g.combat.val (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val ++ [.FinishAttacks, .Concede]

@[step] theorem attack_domain_menu (g : Game) (h : AttackDomain g) :
    Game.legal_actions g ⦃ r => r.val = attackMenu g ⦄ :=
  attack_menu g h.outcome h.triggers_empty h.phase h.point h.combat_bound h.board_bound h.board_cards

/-- Finishing declarations always opens active-player priority. -/
theorem finish_attacks (g : Game) (h : AttackDomain g) :
    Game.apply g g.actor .FinishAttacks ⦃ r => r.1 = .Ok () ∧
      r.2 = {g with actor := g.active, priority_point := some .AfterAttackers, priority := ⟨g.active, g.active, false⟩} ⦄ := by
  unfold Game.apply
  simp only [h.outcome, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, OpeningAPI.player_ne, ne_eq, not_true_eq_false, decide_false, bind_ok]
  step with attack_domain_menu g h
  rw [contains_refines]
  have hm : Action.FinishAttacks ∈ v.val := by simp [v_post, attackMenu]
  simp only [alloc.vec.Vec.deref, Slice.from_val, hm, decide_true, ↓reduceIte, bind_ok]
  rw [Foundation.player_index_refines]
  simp [Game.open_priority, interaction.PriorityWindow.new, h.outcome, TriggerPlacement.empty_actor_eq _ h.triggers_empty]

/-- An unavailable declaration action is rejected without any state change. -/
theorem attack_illegal (g : Game) (h : AttackDomain g) (a : Action)
    (ha : a ∉ attackMenu g) :
    Game.apply g g.actor a ⦃ r => r.1 = .Err (.IllegalAction a g.phase) ∧ r.2 = g ⦄ := by
  unfold Game.apply
  simp only [h.outcome, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, OpeningAPI.player_ne, ne_eq, not_true_eq_false, decide_false, bind_ok]
  step with attack_domain_menu g h
  rw [contains_refines]
  simp [alloc.vec.Vec.deref, v_post, ha]

def newCombat (id : U8) : Combat :=
  { attacker := id, blockers := alloc.vec.Vec.new U8, blocked := false,
    assigned := alloc.vec.Vec.new U16, assigned_player := 0#u16 }

/-- The selected permanent taps unless vigilant; one fresh empty combat record is appended.
    Exact ordered frame includes every seat, zone and non-combat game field. -/
theorem attack (g : Game) (h : AttackDomain g) (id : U8)
    (hc : g.combat.length ≤ 40) (hm : Action.Attack id ∈ attackMenu g) :
    Game.apply g g.actor (.Attack id) ⦃ r => r.1 = .Ok () ∧
      ∃ (n : Usize) (p : Permanent) (board : alloc.vec.Vec Permanent) (combat : alloc.vec.Vec Combat),
        n.val < (seat g).board.val.length ∧ (seat g).board.val[n.val]? = some p ∧ p.id = id ∧
        board.val = (seat g).board.val.set n.val {p with tapped := !(SpellCharacteristics.grants (PermanentKeywords.intrinsic p) p.temporary.grants).vigilance} ∧
        combat.val = g.combat.val ++ [newCombat id] ∧
        r.2 = {g with seats := g.seats.set (actorIndex g.actor) {seat g with board}, combat} ⦄ := by
  have hex : ∃ p ∈ (seat g).board.val, p.id = id := by
    have hm' : Action.Attack id ∈ attacks g.combat.val (seat g).board.val := by simpa [attackMenu] using hm
    obtain ⟨p, hp, hid, _⟩ := (attack_mem _ _ _).mp hm'
    exact ⟨p, hp, hid⟩
  unfold Game.apply
  simp only [h.outcome, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, OpeningAPI.player_ne, ne_eq, not_true_eq_false, decide_false, bind_ok]
  step with attack_domain_menu g h
  rw [contains_refines]
  have hmem : Action.Attack id ∈ v.val := by rw [v_post]; exact hm
  simp only [alloc.vec.Vec.deref, Slice.from_val, hmem, decide_true, ↓reduceIte, bind_ok,
    player_index_exact]
  have hib := actor_index_bound g.actor
  have hb := h.board_bound
  simp only [seat_at] at hb
  have hscan := CombatLookup.attack_index g.seats (actorIndex g.actor) hib id
    (by simpa [seat, OpeningRound.get, actorFin] using hb)
    (by simpa [seat, OpeningRound.get, actorFin] using hex)
  step with hscan as ⟨n, hn, hnid⟩
  step as ⟨readSeat, hreadSeat⟩
  step as ⟨readPermanent, hreadPermanent⟩
  have hreadMem : readPermanent ∈ readSeat.board.val := by
    rw [hreadPermanent]
    exact List.getElem_mem _
  have hcard : readPermanent.card.val < 52 := h.board_cards readPermanent (by
    cases ha : g.actor <;>
      simpa [hreadSeat, ha, actorIndex, TwoDeck.player, TwoDeck.atPlayer] using hreadMem)
  rw [PermanentKeywords.refines readPermanent hcard]
  simp only [bind_ok, Keywords.tapping_refines, Keywords.characteristics]
  step as ⟨s1, back, hs1, hback⟩
  have hidx : n.val < s1.board.val.length := by simpa [hs1] using hn
  step as ⟨p, back1, hp, hback1⟩
  have hsame : readPermanent = p := by simp only [hreadPermanent, hp, hreadSeat, hs1]
  step
  simp only [Option.isNone_none, ↓reduceIte, TriggerPlacement.empty_actor_eq _ h.triggers_empty, bind_ok, WP.spec_ok, true_and]
  refine ⟨n, p, back1 {p with tapped := !(SpellCharacteristics.grants (PermanentKeywords.intrinsic p) p.temporary.grants).vigilance}, v1, ?_, ?_, ?_, ?_, v1_post, ?_⟩
  · simpa [seat, OpeningRound.get, actorFin] using hn
  · simp [seat, OpeningRound.get, actorFin, hp, hs1, hn]
  · simpa [← hs1, List.getElem?_eq_getElem hidx, hp] using hnid
  · simp [hback1, hp, hs1, seat, OpeningRound.get, actorFin, Keywords.characteristics]
  · simp [hback, hs1, seat, OpeningRound.get, actorFin, hsame, Keywords.characteristics]

structure BlockDomain (g : Game) : Prop where
  flying : FlyingLegality.Domain g
  point : g.priority_point = none
  phase : g.phase = .Block
  outcome : g.outcome = none
  board_bound : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.length ≤ 40
  board_cards : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val,
    p.card.val < 52
  combat_bound : g.combat.length ≤ 40
  blockers_bound : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40 ∧ c.assigned.length ≤ 40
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
  step with CombatLookup.combat_index g attacker h.combat_bound hex as ⟨n, hn, hnid⟩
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

end CombatAPI
