import Mana

open Aeneas Aeneas.Std mtg_engine

namespace CombatMenus
open Mana

/-- The attack declaration menu is precisely the eligible board subsequence. -/
def eligible (p : Permanent) : Bool :=
  !(p.card.val == 0 || p.card.val == 7) && !p.tapped && !p.sick

def attacks (board : List Permanent) : List Action :=
  (board.filter eligible).map (fun p => .Attack p.id)

theorem attacks_take_succ (board : List Permanent) (i : Nat) (hi : i < board.length) :
    attacks (board.take (i + 1)) = attacks (board.take i) ++
      (if eligible board[i] then [.Attack board[i].id] else []) := by
  unfold attacks
  rw [List.take_add_one]
  simp only [List.getElem?_eq_getElem hi, Option.toList_some, List.filter_append,
    List.filter_cons, List.filter_nil, List.map_append]
  split <;> simp only [List.map_cons, List.map_nil]

@[step] theorem attack_loop (seat : Seat)
    (hb : seat.board.length ≤ 40)
    (hc : ∀ p ∈ seat.board.val, p.card.val < 14) :
    Game.legal_actions_loop2 seat (alloc.vec.Vec.new Action) 0#usize
      ⦃ r => r.val = attacks seat.board.val ⦄ := by
  unfold Game.legal_actions_loop2
  apply loop.spec_decr_nat
    (fun x => seat.board.length - x.2.val)
    (fun x => x.2.val ≤ seat.board.length ∧
      x.1.val = attacks (seat.board.val.take x.2.val))
  · rintro ⟨actions, i⟩ ⟨hi, ha⟩
    dsimp only at hi ha
    have hl : actions.length ≤ i.val := by
      rw [show actions.length = actions.val.length from rfl, ha]
      simp only [attacks, List.length_map]
      exact le_trans (List.length_filter_le _ _) (List.length_take_le _ _)
    unfold Game.legal_actions_loop2.body
    by_cases hlt : i < alloc.vec.Vec.len seat.board
    · have hidx : i.val < seat.board.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨p, hp⟩
      have hcard : p.card.val < 14 := hc p (by rw [hp]; exact List.getElem_mem _)
      rw [land_refines p.card hcard]
      simp only [bind_ok]
      split_ifs with hland htapped hsick
      all_goals step
      all_goals try step
      all_goals
        simp_all [attacks_take_succ, eligible]
      all_goals scalar_tac
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hend : i.val = seat.board.length := by scalar_tac
      simpa [hend, attacks] using ha
  · simp [attacks]

@[step] theorem attack_menu (g : Game) (ho : g.outcome = none)
    (hp : g.phase = .Attack)
    (hb : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.length ≤ 40)
    (hc : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val,
      p.card.val < 14) :
    Game.legal_actions g ⦃ r =>
      r.val = attacks (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val ++
        [.FinishAttacks, .Concede] ⦄ := by
  unfold Game.legal_actions
  simp only [ho, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rw [Foundation.player_index_refines]
  cases ha : g.actor <;> simp only [bind_ok, hp]
  all_goals
    simp only [ha, TwoDeck.player, TwoDeck.atPlayer] at hb hc ⊢
    step as ⟨seat, hseat⟩
    step with attack_loop seat (by simpa [hseat] using hb) (by simpa [hseat] using hc)
    have hlen : (attacks seat.board.val).length ≤ 40 :=
      le_trans (by simp [attacks]; exact List.length_filter_le _ _) (by simpa [hseat] using hb)
    step
    step
    all_goals first | scalar_tac | simp_all [List.append_assoc]

theorem attack_mem (board : List Permanent) (id : U8) :
    Action.Attack id ∈ attacks board ↔
      ∃ p ∈ board, p.id = id ∧ ¬(p.card.val = 0 ∨ p.card.val = 7) ∧
        p.tapped = false ∧ p.sick = false := by
  simp only [attacks, List.mem_map, List.mem_filter, Action.Attack.injEq]
  simp [eligible, and_assoc, and_left_comm, and_comm]

@[step] theorem assignment_loop (c : Combat) (hb : c.blockers.length ≤ 40) :
    Game.legal_actions_loop4 (alloc.vec.Vec.new Action) c 0#usize
      ⦃ r => r.val = c.blockers.val.map (fun b => .Assign c.attacker b) ⦄ := by
  unfold Game.legal_actions_loop4
  apply loop.spec_decr_nat
    (fun x => c.blockers.length - x.2.val)
    (fun x => x.2.val ≤ c.blockers.length ∧
      x.1.val = (c.blockers.val.take x.2.val).map (fun b => .Assign c.attacker b))
  · rintro ⟨actions, i⟩ ⟨hi, ha⟩
    dsimp only at hi ha
    have hl : actions.length ≤ i.val := by
      rw [show actions.length = actions.val.length from rfl, ha, List.length_map]
      exact List.length_take_le _ _
    unfold Game.legal_actions_loop4.body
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

theorem contains_ids (xs : Slice U8) (a : U8) :
    core.slice.Slice.contains core.cmp.PartialEqU8 xs a =
      .ok (decide (a ∈ xs.val)) := by
  unfold core.slice.Slice.contains
  change List.anyM (core.cmp.PartialEqU8.eq a) xs.val = _
  generalize xs.val = l
  induction l with
  | nil => simp [List.anyM, pure_tc_eq]
  | cons x l ih =>
    by_cases h : a = x <;> simp [List.anyM, core.cmp.PartialEqU8, ih, h, pure_tc_eq, lift]

@[step] theorem clone_vec {α : Type} (inst : core.clone.Clone α) (v : alloc.vec.Vec α)
    (h : ∀ x ∈ v.val, inst.clone x = .ok x) :
    alloc.vec.CloneVec.clone inst v ⦃ r => r = v ⦄ := by
  unfold alloc.vec.CloneVec.clone
  step with Slice.clone_spec h
  rw [← s_post]

@[step] theorem clone_combat (c : Combat) :
    Combat.Insts.CoreCloneClone.clone c ⦃ r => r = c ⦄ := by
  unfold Combat.Insts.CoreCloneClone.clone
  simp only [core.clone.impls.CloneU8.clone, core.clone.impls.CloneBool.clone, lift, bind_ok]
  step with clone_vec core.clone.CloneU8 c.blockers (by intros; rfl)
  step with clone_vec core.clone.CloneU16 c.assigned (by intros; rfl)
  simp_all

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

@[step] theorem block_targets (cs : alloc.vec.Vec Combat) (a : alloc.vec.Vec Action) (id : U8)
    (hc : cs.length ≤ 40) (ha : a.length ≤ 1600) :
    Game.legal_actions_loop3_loop0 cs a id 0#usize
      ⦃ r => r.val = a.val ++ cs.val.map (fun c => .Block id c.attacker) ⦄ := by
  unfold Game.legal_actions_loop3_loop0
  apply loop.spec_decr_nat
    (fun x => cs.length - x.2.val)
    (fun x => x.2.val ≤ cs.length ∧
      x.1.val = a.val ++ (cs.val.take x.2.val).map (fun c => .Block id c.attacker))
  · rintro ⟨actions, i⟩ ⟨hi, he⟩
    dsimp only at hi he
    have hl : actions.length ≤ a.length + i.val := by
      change actions.val.length ≤ a.val.length + i.val
      rw [he, List.length_append, List.length_map]
      have := List.length_take_le i.val cs.val
      omega
    unfold Game.legal_actions_loop3_loop0.body
    by_cases hlt : i < alloc.vec.Vec.len cs
    · have hidx : i.val < cs.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step
      step with clone_combat
      step
      step
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [actions1_post, he, c1_post, c_post, c_index1_post, List.take_add_one]
      simp only [List.getElem?_eq_getElem hidx, Option.toList_some, List.map_append,
        List.map_cons, List.map_nil, List.append_assoc]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hend : i.val = cs.length := by scalar_tac
      simpa [hend] using he
  · simp

/-- Sickness is deliberately absent from blocker eligibility. -/
def blockChoices (cs : List Combat) (p : Permanent) : List Action :=
  if p.card.val = 0 ∨ p.card.val = 7 then []
  else if p.tapped then []
  else if ∃ c ∈ cs, p.id ∈ c.blockers.val then []
  else cs.map (fun c => .Block p.id c.attacker)

def blocks (cs : List Combat) (board : List Permanent) : List Action :=
  board.flatMap (blockChoices cs)

theorem blockChoices_length (cs : List Combat) (p : Permanent) :
    (blockChoices cs p).length ≤ cs.length := by
  unfold blockChoices
  split_ifs <;> simp

theorem blocks_length (cs : List Combat) (board : List Permanent) :
    (blocks cs board).length ≤ board.length * cs.length := by
  induction board with
  | nil => simp [blocks]
  | cons p ps ih =>
    have := blockChoices_length cs p
    simp only [blocks, List.flatMap_cons, List.length_append, List.length_cons] at *
    nlinarith

theorem blocks_take_succ (cs : List Combat) (board : List Permanent) (i : Nat)
    (hi : i < board.length) :
    blocks cs (board.take (i + 1)) = blocks cs (board.take i) ++ blockChoices cs board[i] := by
  unfold blocks
  rw [List.take_add_one]
  simp only [List.getElem?_eq_getElem hi, Option.toList_some, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]

@[step] theorem block_loop (g : Game) (seat : Seat)
    (hb : seat.board.length ≤ 40) (hc : g.combat.length ≤ 40)
    (hcards : ∀ p ∈ seat.board.val, p.card.val < 14) :
    Game.legal_actions_loop3 g.seats g.active g.actor g.turn g.rng g.next_id
      g.land_played g.combat g.kept g.declarations g.mulligans g.bottom g.outcome
      seat (alloc.vec.Vec.new Action) 0#usize
      ⦃ r => r.val = blocks g.combat.val seat.board.val ⦄ := by
  unfold Game.legal_actions_loop3
  apply loop.spec_decr_nat
    (fun x => seat.board.length - x.2.val)
    (fun x => x.2.val ≤ seat.board.length ∧
      x.1.val = blocks g.combat.val (seat.board.val.take x.2.val))
  · rintro ⟨actions, i⟩ ⟨hi, he⟩
    dsimp only at hi he
    have hl : actions.length ≤ 1600 := by
      have := blocks_length g.combat.val (seat.board.val.take i.val)
      have ht := List.length_take_le i.val seat.board.val
      rw [← he] at this
      change actions.val.length ≤ 1600
      have hcl : g.combat.val.length ≤ 40 := hc
      have hil : i.val ≤ 40 := le_trans hi hb
      nlinarith
    unfold Game.legal_actions_loop3.body
    by_cases hlt : i < alloc.vec.Vec.len seat.board
    · have hidx : i.val < seat.board.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨p, hp⟩
      have hcard : p.card.val < 14 := hcards p (by rw [hp]; exact List.getElem_mem _)
      rw [land_refines p.card hcard]
      simp only [bind_ok]
      split_ifs with hland htapped
      all_goals try (step with blocker_used as ⟨used, hu⟩; simp only [hu]; split_ifs)
      all_goals try (step with block_targets)
      all_goals step
      all_goals simp_all [blocks_take_succ, blockChoices]
      all_goals scalar_tac
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hend : i.val = seat.board.length := by scalar_tac
      simpa [hend] using he
  · simp [blocks]

@[step] theorem block_menu (g : Game) (ho : g.outcome = none)
    (hp : g.phase = .Block) (hcombat : g.combat.length ≤ 40)
    (hb : (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.length ≤ 40)
    (hc : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val,
      p.card.val < 14) :
    Game.legal_actions g ⦃ r =>
      r.val = blocks g.combat.val (TwoDeck.atPlayer g.seats (TwoDeck.player g.actor)).board.val ++
        [.FinishBlocks, .Concede] ⦄ := by
  unfold Game.legal_actions
  simp only [ho, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rw [Foundation.player_index_refines]
  cases ha : g.actor <;> simp only [bind_ok, hp]
  all_goals
    simp only [ha, TwoDeck.player, TwoDeck.atPlayer] at hb hc ⊢
    step as ⟨seat, hs⟩
    have hloop := block_loop g seat (by simpa [hs] using hb) hcombat (by simpa [hs] using hc)
    simp only [ha, ho] at hloop
    step with hloop
    have hl := blocks_length g.combat.val seat.board.val
    have hsb : seat.board.val.length ≤ 40 := by simpa [hs] using hb
    have hcb : g.combat.val.length ≤ 40 := hcombat
    have hlen : (blocks g.combat.val seat.board.val).length ≤ 1600 := by nlinarith
    step
    step
    all_goals first | scalar_tac | simp_all [List.append_assoc]

theorem block_mem (cs : List Combat) (board : List Permanent) (blocker attacker : U8) :
    Action.Block blocker attacker ∈ blocks cs board ↔
      (∃ p ∈ board, p.id = blocker ∧ ¬(p.card.val = 0 ∨ p.card.val = 7) ∧
        p.tapped = false) ∧ (∀ c ∈ cs, blocker ∉ c.blockers.val) ∧
      ∃ c ∈ cs, c.attacker = attacker := by
  simp only [blocks, List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, hm⟩
    unfold blockChoices at hm
    split_ifs at hm with hl ht hu <;> try simp only [List.not_mem_nil] at hm
    simp only [List.mem_map, Action.Block.injEq] at hm
    obtain ⟨c, hc, hid, ha⟩ := hm
    exact ⟨⟨p, hp, hid, hl, by simpa using ht⟩, by simpa [hid] using hu, c, hc, ha⟩
  · rintro ⟨⟨p, hp, hid, hl, ht⟩, hu, c, hc, ha⟩
    refine ⟨p, hp, ?_⟩
    have hn : ¬∃ c ∈ cs, p.id ∈ c.blockers.val := by simpa [hid] using hu
    simp only [blockChoices, hl, ht, hn, Bool.false_eq_true, ↓reduceIte, List.mem_map, Action.Block.injEq]
    exact ⟨c, hc, hid, ha⟩

end CombatMenus
