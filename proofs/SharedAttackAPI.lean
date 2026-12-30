import SharedAttackMenu
import SharedCombatLookup
import CombatAPI

open Aeneas Aeneas.Std mtg_engine
namespace SharedAttackAPI
open CombatMenus OpeningActions OpeningRound OpeningTransition DeploymentAPI

structure AttackDomain (g : Game) : Prop where
  combat_bound : g.combat.length ≤ 240
  point : g.priority_point = none
  phase : g.phase = .Attack
  outcome : g.outcome = none
  board_bound : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.length ≤ 240
  board_cards : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val,
    p.card.val < 60
  triggers_empty : g.triggers.pending.val = []

def attackMenu (g : Game) :=
  attacks g.combat.val (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val ++ [.FinishAttacks, .Concede]

@[step] theorem attack_domain_menu (g : Game) (h : AttackDomain g) :
    Game.legal_actions g ⦃ r => r.val = attackMenu g ⦄ :=
  SharedAttackMenu.attack_menu g h.outcome h.triggers_empty h.phase h.point h.combat_bound h.board_bound h.board_cards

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
    (hc : g.combat.length ≤ 240) (hm : Action.Attack id ∈ attackMenu g) :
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
  have hscan := SharedCombatLookup.attack_index g.seats (actorIndex g.actor) hib id
    (by simpa [seat, OpeningRound.get, actorFin] using hb)
    (by simpa [seat, OpeningRound.get, actorFin] using hex)
  step with hscan as ⟨n, hn, hnid⟩
  step as ⟨readSeat, hreadSeat⟩
  step as ⟨readPermanent, hreadPermanent⟩
  have hreadMem : readPermanent ∈ readSeat.board.val := by
    rw [hreadPermanent]
    exact List.getElem_mem _
  have hcard : readPermanent.card.val < 60 := h.board_cards readPermanent (by
    cases ha : g.actor <;>
      simpa [hreadSeat, ha, actorIndex, TwoDeck.player, TwoDeck.atPlayer] using hreadMem)
  rw [PermanentKeywords.expanded_refines readPermanent hcard]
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


#print axioms attack
#print axioms finish_attacks
end SharedAttackAPI
