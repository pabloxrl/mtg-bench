import CombatSupport
import AttackEligibility
import FlyingLegality
import TriggerPlacement

open Aeneas Aeneas.Std mtg_engine

set_option maxHeartbeats 200000
namespace CombatMenus
open Mana

/-- The attack declaration menu is precisely the eligible board subsequence. -/
def eligible (cs : List Combat) (p : Permanent) : Bool :=
  !(p.token.isNone && (p.card.val == 0 || p.card.val == 7 || p.card.val == 19 || p.card.val == 37)) && !p.tapped && (!p.sick || (SpellCharacteristics.grants (PermanentKeywords.intrinsic p) p.temporary.grants).haste) &&
    !decide (p.id ∈ cs.map Combat.attacker)

def attacks (cs : List Combat) (board : List Permanent) : List Action :=
  (board.filter (eligible cs)).map (fun p => .Attack p.id)

theorem attacks_take_succ (cs : List Combat) (board : List Permanent) (i : Nat) (hi : i < board.length) :
    attacks cs (board.take (i + 1)) = attacks cs (board.take i) ++
      (if eligible cs board[i] then [.Attack board[i].id] else []) := by
  unfold attacks
  rw [List.take_add_one]
  simp only [List.getElem?_eq_getElem hi, Option.toList_some, List.filter_append,
    List.filter_cons, List.filter_nil, List.map_append]
  split <;> simp only [List.map_cons, List.map_nil]

@[step] theorem attack_loop (g : Game) (seat : Seat) (hcombat : g.combat.length ≤ 40)
    (hb : seat.board.length ≤ 40)
    (hc : ∀ p ∈ seat.board.val, p.card.val < 52) :
    Game.decision_actions_loop4 g.seats g.active g.actor g.turn g.rng g.next_id
      g.land_played g.priority_point g.mana g.stack g.triggers g.priority g.combat g.first_damage_step g.early_participants g.kept g.declarations g.mulligans g.bottom g.outcome seat (alloc.vec.Vec.new Action) 0#usize
      ⦃ r => r.val = attacks g.combat.val seat.board.val ⦄ := by
  unfold Game.decision_actions_loop4
  apply loop.spec_decr_nat
    (fun x => seat.board.length - x.2.val)
    (fun x => x.2.val ≤ seat.board.length ∧
      x.1.val = attacks g.combat.val (seat.board.val.take x.2.val))
  · rintro ⟨actions, i⟩ ⟨hi, ha⟩
    dsimp only at hi ha
    have hl : actions.length ≤ i.val := by
      rw [show actions.length = actions.val.length from rfl, ha]
      simp only [attacks, List.length_map]
      exact le_trans (List.length_filter_le _ _) (List.length_take_le _ _)
    unfold Game.decision_actions_loop4.body
    by_cases hlt : i < alloc.vec.Vec.len seat.board
    · have hidx : i.val < seat.board.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨p, hp⟩
      have hcard : p.card.val < 52 := hc p (by rw [hp]; exact List.getElem_mem _)
      rw [expanded_permanent_land_refines p (by omega)]
      simp only [bind_ok]
      split_ifs with hland htapped
      all_goals try (rw [PermanentKeywords.refines p hcard, bind_ok, Keywords.control_refines]; simp only [Keywords.characteristics, bind_ok]; split_ifs)
      all_goals try (step with AttackEligibility.used as ⟨used, hu⟩; simp only [hu]; split_ifs)
      all_goals step
      all_goals try step
      all_goals
        simp_all [attacks_take_succ, eligible, Keywords.characteristics]
      all_goals scalar_tac
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hend : i.val = seat.board.length := by scalar_tac
      simpa [hend, attacks] using ha
  · simp [attacks]

@[step] theorem attack_menu (g : Game) (ho : g.outcome = none)
    (empty : g.triggers.pending.val = [])
    (hp : g.phase = .Attack) (point : g.priority_point = none) (hcombat : g.combat.length ≤ 40)
    (hb : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.length ≤ 40)
    (hc : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val,
      p.card.val < 52) :
    Game.legal_actions g ⦃ r =>
      r.val = attacks g.combat.val (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val ++
        [.FinishAttacks, .Concede] ⦄ := by
  unfold Game.legal_actions
  simp only [ho, point, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, TriggerPlacement.empty_actor_eq _ empty, bind_ok]
  unfold Game.decision_actions
  rw [Foundation.player_index_refines]
  cases ha : g.actor <;> simp only [bind_ok, hp]
  all_goals
    simp only [ha, TwoDeck.player, TwoDeck.atPlayer] at hb hc ⊢
    step as ⟨seat, hseat⟩
    have hloop := attack_loop g seat hcombat (by simpa [hseat] using hb) (by simpa [hseat] using hc)
    simp only [ha] at hloop
    step with hloop
    have hlen : (attacks g.combat.val seat.board.val).length ≤ 40 :=
      le_trans (by simp [attacks]; exact List.length_filter_le _ _) (by simpa [hseat] using hb)
    step
    step
    all_goals first | scalar_tac | (simp_all [List.append_assoc]; try rfl)

theorem attack_mem (cs : List Combat) (board : List Permanent) (id : U8) :
    Action.Attack id ∈ attacks cs board ↔
      ∃ p ∈ board, p.id = id ∧ (p.token.isSome = true ∨ ¬(p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.card.val = 37)) ∧
        p.tapped = false ∧ (p.sick = false ∨ (SpellCharacteristics.grants (PermanentKeywords.intrinsic p) p.temporary.grants).haste = true) ∧
        p.id ∉ cs.map Combat.attacker := by
  simp only [attacks, List.mem_map, List.mem_filter, Action.Attack.injEq]
  simp [eligible, and_assoc, and_left_comm, and_comm]

@[step] theorem assignment_loop (c : Combat) (hb : c.blockers.length ≤ 40) :
    Game.decision_actions_loop6 (alloc.vec.Vec.new Action) c 0#usize
      ⦃ r => r.val = c.blockers.val.map (fun b => .Assign c.attacker b) ⦄ := by
  unfold Game.decision_actions_loop6
  apply loop.spec_decr_nat
    (fun x => c.blockers.length - x.2.val)
    (fun x => x.2.val ≤ c.blockers.length ∧
      x.1.val = (c.blockers.val.take x.2.val).map (fun b => .Assign c.attacker b))
  · rintro ⟨actions, i⟩ ⟨hi, ha⟩
    dsimp only at hi ha
    have hl : actions.length ≤ i.val := by
      rw [show actions.length = actions.val.length from rfl, ha, List.length_map]
      exact List.length_take_le _ _
    unfold Game.decision_actions_loop6.body
    by_cases hlt : i < alloc.vec.Vec.len c.blockers
    · have hidx : i.val < c.blockers.val.length := by scalar_tac
      have htake := List.take_add_one (l := c.blockers.val) (i := i.val)
      simp only [hlt, ↓reduceIte]
      step
      step
      step
      all_goals simp_all only [htake, List.getElem?_eq_getElem hidx, Option.toList_some, List.map_append, List.map_cons, List.map_nil]
      all_goals scalar_tac
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hend : i.val = c.blockers.length := by scalar_tac
      simpa [hend] using ha
  · simp

@[step] theorem blocker_used (g : Game) (id : U8) (hb : g.combat.length ≤ 40) :
    Game.blocker_used g id ⦃ r => r = decide (∃ c ∈ g.combat.val, id ∈ c.blockers.val) ⦄ := by
  unfold Game.blocker_used Game.blocker_used_loop
  apply loop.spec_decr_nat
    (fun i => g.combat.length - i.val)
    (fun i => i.val ≤ g.combat.length ∧
      ∀ j, j < i.val → ∀ h : j < g.combat.val.length, id ∉ g.combat.val[j].blockers.val)
  · intro i ⟨hi, hprior⟩
    unfold Game.blocker_used_loop.body
    by_cases hlt : i < alloc.vec.Vec.len g.combat
    · have hidx : i.val < g.combat.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨c, hc⟩
      rw [contains_ids]
      simp only [alloc.vec.Vec.deref, Slice.from_val, bind_ok]
      by_cases hm : id ∈ c.blockers.val
      · simp only [hm, decide_true, Bool.true_eq, ↓reduceIte, WP.spec_ok]
        exact (decide_eq_true (show ∃ c ∈ g.combat.val, id ∈ c.blockers.val from
          ⟨c, by rw [hc]; exact List.getElem_mem _, hm⟩))
      · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]
        step
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        intro j hj hjb
        by_cases he : j = i.val
        · subst j; simpa [hc] using hm
        · apply hprior j (by scalar_tac) hjb
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have he : i.val = g.combat.length := by scalar_tac
      have hn : ¬∃ c ∈ g.combat.val, id ∈ c.blockers.val := by
        rintro ⟨c, hc, hm⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
        exact hprior j (by scalar_tac) hj hm
      simp [hn]
  · simp

def targets (ab : List Permanent) (blocker : Permanent) (cs : List Combat) : List Combat :=
  cs.filter (fun c => FlyingLegality.allowed ab blocker c.attacker)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 200000 in
@[step] theorem block_targets (g : Game) (d : FlyingLegality.Domain g)
    (a : alloc.vec.Vec Action) (blocker : Permanent) (hcard : blocker.card.val < 52)
    (hc : g.combat.length ≤ 40) (ha : a.length ≤ 1600) :
    Game.decision_actions_loop5_loop0 g.seats g.active g.actor g.turn g.rng g.next_id
      g.land_played g.priority_point g.mana g.stack g.triggers g.priority g.combat g.first_damage_step g.early_participants g.kept g.declarations g.mulligans g.bottom g.outcome
      a blocker.id blocker.card blocker.token blocker.tapped blocker.sick blocker.damage blocker.plus_one_counters blocker.temporary 0#usize
      ⦃ r => r.val = a.val ++ (targets
        (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val blocker g.combat.val).map
          (fun c => .Block blocker.id c.attacker) ⦄ := by
  let ab := (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val
  unfold Game.decision_actions_loop5_loop0
  apply loop.spec_decr_nat
    (fun x => g.combat.length - x.2.val)
    (fun x => x.2.val ≤ g.combat.length ∧
      x.1.val = a.val ++ (targets ab blocker (g.combat.val.take x.2.val)).map (fun c => .Block blocker.id c.attacker))
  · rintro ⟨actions, i⟩ ⟨hi, he⟩
    dsimp only at hi he
    have hl : actions.length ≤ a.length + i.val := by
      change actions.val.length ≤ a.val.length + i.val
      rw [he, List.length_append, List.length_map]
      have := List.length_filter_le (fun c => FlyingLegality.allowed ab blocker c.attacker) (g.combat.val.take i.val)
      have := List.length_take_le i.val g.combat.val
      unfold targets
      omega
    unfold Game.decision_actions_loop5_loop0.body
    by_cases hlt : i < alloc.vec.Vec.len g.combat
    · have hidx : i.val < g.combat.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨c, hlookup⟩
      have hm : c ∈ g.combat.val := by rw [hlookup]; exact List.getElem_mem _
      have domain : FlyingLegality.Domain {g with phase := .Block} := ⟨d.bound, d.cards, d.unique, d.attackers⟩
      step with FlyingLegality.refines {g with phase := .Block} domain blocker hcard c hm as ⟨allowed, hal⟩
      simp only [hal]
      unfold add_block_action
      split_ifs with hallowed
      all_goals step
      all_goals try step
      all_goals refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      · rw [actions1_post, he, c_index1_post]
        rw [List.take_add_one]
        simp only [targets, List.getElem?_eq_getElem hidx, Option.toList_some,
          List.filter_append, List.filter_cons, List.filter_nil, List.map_append]
        simp only [← hlookup, ab, hallowed, ↓reduceIte, List.map_cons, List.map_nil, List.append_assoc]
      · rw [actions1_post, List.take_add_one]
        simp only [targets, List.getElem?_eq_getElem hidx, Option.toList_some,
          List.filter_append, List.filter_cons, List.filter_nil, List.map_append]
        simpa only [targets, ← hlookup, ab, hallowed, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.append_nil] using he
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hend : i.val = g.combat.length := by scalar_tac
      simpa [hend, ab] using he
  · simp [targets]

/-- Sickness is deliberately absent from blocker eligibility. -/
def blockChoices (ab : List Permanent) (cs : List Combat) (p : Permanent) : List Action :=
  if p.token = none ∧ (p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.card.val = 37) then []
  else if p.tapped then []
  else if ∃ c ∈ cs, p.id ∈ c.blockers.val then []
  else (targets ab p cs).map (fun c => .Block p.id c.attacker)

def blocks (ab : List Permanent) (cs : List Combat) (board : List Permanent) : List Action :=
  board.flatMap (blockChoices ab cs)

theorem blockChoices_length (ab : List Permanent) (cs : List Combat) (p : Permanent) :
    (blockChoices ab cs p).length ≤ cs.length := by
  unfold blockChoices
  split_ifs <;> simp [targets, List.length_filter_le]

theorem blocks_length (ab : List Permanent) (cs : List Combat) (board : List Permanent) :
    (blocks ab cs board).length ≤ board.length * cs.length := by
  induction board with
  | nil => simp [blocks]
  | cons p ps ih =>
    have := blockChoices_length ab cs p
    simp only [blocks, List.flatMap_cons, List.length_append, List.length_cons] at *
    nlinarith

theorem blocks_take_succ (ab : List Permanent) (cs : List Combat) (board : List Permanent) (i : Nat)
    (hi : i < board.length) :
    blocks ab cs (board.take (i + 1)) = blocks ab cs (board.take i) ++ blockChoices ab cs board[i] := by
  unfold blocks
  rw [List.take_add_one]
  simp only [List.getElem?_eq_getElem hi, Option.toList_some, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]

@[step] theorem block_loop (g : Game) (d : FlyingLegality.Domain g) (seat : Seat)
    (hb : seat.board.length ≤ 40) (hc : g.combat.length ≤ 40)
    (hcards : ∀ p ∈ seat.board.val, p.card.val < 52) :
    Game.decision_actions_loop5 g.seats g.active g.actor g.turn g.rng g.next_id
      g.land_played g.priority_point g.mana g.stack g.triggers g.priority g.combat g.first_damage_step g.early_participants g.kept g.declarations g.mulligans g.bottom g.outcome
      seat (alloc.vec.Vec.new Action) 0#usize
      ⦃ r => r.val = blocks (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val g.combat.val seat.board.val ⦄ := by
  unfold Game.decision_actions_loop5
  apply loop.spec_decr_nat
    (fun x => seat.board.length - x.2.val)
    (fun x => x.2.val ≤ seat.board.length ∧
      x.1.val = blocks (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val g.combat.val (seat.board.val.take x.2.val))
  · rintro ⟨actions, i⟩ ⟨hi, he⟩
    dsimp only at hi he
    have hl : actions.length ≤ 1600 := by
      have := blocks_length (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val g.combat.val (seat.board.val.take i.val)
      have ht := List.length_take_le i.val seat.board.val
      rw [← he] at this
      change actions.val.length ≤ 1600
      have hcl : g.combat.val.length ≤ 40 := hc
      have hil : i.val ≤ 40 := le_trans hi hb
      nlinarith
    unfold Game.decision_actions_loop5.body
    by_cases hlt : i < alloc.vec.Vec.len seat.board
    · have hidx : i.val < seat.board.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨p, hp⟩
      simp only [clone_permanent, bind_ok]
      have hcard : p.card.val < 52 := hcards p (by rw [hp]; exact List.getElem_mem _)
      rw [expanded_permanent_land_refines p (by omega)]
      simp only [bind_ok]
      split_ifs with hland htapped
      all_goals try (step with blocker_used as ⟨used, hu⟩; simp only [hu]; split_ifs)
      all_goals try (step with block_targets g d actions p hcard hc hl)
      all_goals step
      all_goals cases token : p.token <;> simp_all [blocks_take_succ, blockChoices]
      all_goals scalar_tac
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hend : i.val = seat.board.length := by scalar_tac
      simpa [hend] using he
  · simp [blocks]

@[step] theorem block_menu (g : Game) (d : FlyingLegality.Domain g) (ho : g.outcome = none)
    (empty : g.triggers.pending.val = [])
    (hp : g.phase = .Block) (point : g.priority_point = none) (hcombat : g.combat.length ≤ 40)
    (hb : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.length ≤ 40)
    (hc : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val,
      p.card.val < 52) :
    Game.legal_actions g ⦃ r =>
      r.val = blocks (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val g.combat.val (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val ++
        [.FinishBlocks, .Concede] ⦄ := by
  unfold Game.legal_actions
  simp only [ho, point, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, TriggerPlacement.empty_actor_eq _ empty, bind_ok]
  unfold Game.decision_actions
  rw [Foundation.player_index_refines]
  cases ha : g.actor <;> simp only [bind_ok, hp]
  all_goals
    simp only [ha, TwoDeck.player, TwoDeck.atPlayer] at hb hc ⊢
    step as ⟨seat, hs⟩
    have hloop := block_loop g d seat (by simpa [hs] using hb) hcombat (by simpa [hs] using hc)
    simp only [ha] at hloop
    step with hloop
    have hl := blocks_length (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val g.combat.val seat.board.val
    have hsb : seat.board.val.length ≤ 40 := by simpa [hs] using hb
    have hcb : g.combat.val.length ≤ 40 := hcombat
    have hlen : (blocks (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val g.combat.val seat.board.val).length ≤ 1600 := by nlinarith
    step
    step
    all_goals first | scalar_tac | (simp_all [List.append_assoc]; try rfl)

theorem block_mem (ab : List Permanent) (cs : List Combat) (board : List Permanent) (blocker attacker : U8) :
    Action.Block blocker attacker ∈ blocks ab cs board ↔
      (∃ p ∈ board, p.id = blocker ∧ ¬(p.token = none ∧ (p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.card.val = 37)) ∧
        p.tapped = false ∧ FlyingLegality.allowed ab p attacker = true) ∧ (∀ c ∈ cs, blocker ∉ c.blockers.val) ∧
      ∃ c ∈ cs, c.attacker = attacker := by
  simp only [blocks, List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, hm⟩
    unfold blockChoices at hm
    split_ifs at hm with hl ht hu <;> try simp only [List.not_mem_nil] at hm
    simp only [targets, List.mem_map, List.mem_filter, Action.Block.injEq] at hm
    obtain ⟨c, ⟨hc, hallowed⟩, hid, ha⟩ := hm
    exact ⟨⟨p, hp, hid, hl, by simpa using ht, by simpa [ha] using hallowed⟩, by simpa [hid] using hu, c, hc, ha⟩
  · rintro ⟨⟨p, hp, hid, hl, ht, hallowed⟩, hu, c, hc, ha⟩
    refine ⟨p, hp, ?_⟩
    have hn : ¬∃ c ∈ cs, p.id ∈ c.blockers.val := by simpa [hid] using hu
    simp only [blockChoices, hl, ht, hn, Bool.false_eq_true, ↓reduceIte, List.mem_map, Action.Block.injEq]
    exact ⟨c, List.mem_filter.mpr ⟨hc, by simpa [ha] using hallowed⟩, hid, ha⟩

end CombatMenus
