import InteractionTargetMenu
import InteractionTargets

open Aeneas Aeneas.Std mtg_engine

namespace InteractionTargetPool

def creatures (board : List Permanent) : List Target :=
  board.flatMap (fun p => if (p.token.isNone && decide (p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.card.val = 37)) = true then []
    else [.Creature p.id])

theorem creatures_bound (board : List Permanent) : (creatures board).length ≤ board.length := by
  induction board with
  | nil => simp [creatures]
  | cons p ps ih =>
    simp only [creatures, List.flatMap_cons, List.length_append, List.length_cons] at *
    split_ifs <;> simp_all <;> omega

theorem creatures_step (board : List Permanent) (i : Nat) (hi : i < board.length) :
    creatures (board.take (i + 1)) = creatures (board.take i) ++
      (if (board[i].token.isNone && decide (board[i].card.val = 0 ∨ board[i].card.val = 7 ∨ board[i].card.val = 19 ∨ board[i].card.val = 37)) = true then []
       else [.Creature board[i].id]) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [creatures, Option.toList_some, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

@[step] theorem append_refines (board : Slice Permanent) (targets : alloc.vec.Vec Target)
    (hb : board.length ≤ 40) (ht : targets.length + board.length < Usize.max)
    (hc : ∀ p ∈ board.val, p.card.val < 52) :
    append_creature_targets board targets ⦃ r => r.val = targets.val ++ creatures board.val ⦄ := by
  unfold append_creature_targets append_creature_targets_loop
  apply loop.spec_decr_nat
    (fun x => board.length - x.2.val)
    (fun x => x.2.val ≤ board.length ∧ x.1.val = targets.val ++ creatures (board.val.take x.2.val))
  · rintro ⟨cur, i⟩ ⟨hi, he⟩
    dsimp only at hi he
    have hlen : cur.length ≤ targets.length + i.val := by
      change cur.val.length ≤ targets.val.length + i.val
      rw [he, List.length_append]
      have := (creatures_bound (board.val.take i.val)).trans (List.length_take_le _ _)
      omega
    unfold append_creature_targets_loop.body
    by_cases hlt : i < Slice.len board
    · have hidx : i.val < board.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨p, hp⟩
      rw [Mana.clone_permanent]
      simp only [bind_ok]
      rw [Mana.permanent_land_refines p (hc p (by rw [hp]; exact List.getElem_mem _))]
      simp only [bind_ok]
      by_cases land : (p.token.isNone && decide (p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.card.val = 37)) = true
      · simp only [land, decide_true, ↓reduceIte, bind_ok]
        step
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [i2_post, creatures_step _ _ hidx, ← hp]
        simp_all
      · simp only [land, decide_false, Bool.false_eq_true, ↓reduceIte]
        step as ⟨next, hn⟩
        step
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [i2_post, creatures_step _ _ hidx, ← hp]
        simp_all [List.append_assoc]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hend : i.val = board.length := by scalar_tac
      simpa [hend] using he
  · simp [creatures]

def targets (g : Game) : List Target :=
  [.Player .One, .Player .Two] ++ creatures g.seats[0].board.val ++ creatures g.seats[1].board.val

@[step] theorem game_catalog_refines (g : Game)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 40)
    (hc : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 52) :
    Game.damage_targets g ⦃ r => r.val = targets g ⦄ := by
  unfold Game.damage_targets
  step as ⟨r0, hr0⟩
  step as ⟨r1, hr1⟩
  have hrlen : r1.length = 2 := by simp [hr1, hr0]
  step as ⟨s0, hs0⟩
  have h0 : s0.board.length ≤ 40 := by simpa [hs0] using hb 0
  simp only [alloc.vec.Vec.deref, bind_ok]
  step with append_refines as ⟨first, hf⟩
  all_goals try (simpa [hs0] using hb 0)
  all_goals try (simpa [hs0] using hc 0)
  all_goals try scalar_tac
  have hflen : first.length ≤ 42 := by
    have h := creatures_bound s0.board.val
    simp only [alloc.vec.Vec.length, hf, List.length_append, Slice.from_val] at *
    omega
  step as ⟨s1, hs1⟩
  have h1 : s1.board.length ≤ 40 := by simpa [hs1] using hb 1
  have hfbound := creatures_bound s0.board.val
  step with append_refines as ⟨second, hs⟩
  all_goals try (simpa [hs1] using hb 1)
  all_goals try (simpa [hs1] using hc 1)
  all_goals try (simp_all only [alloc.vec.Vec.length, Slice.from_val, List.length_append,
    List.length_cons, List.length_nil]; scalar_tac)
  simp_all [targets, List.append_assoc]

/-- Compatibility specialization for previously proved board domains. -/
@[step] theorem game_refines (g : Game)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 40)
    (hc : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 34) :
    Game.damage_targets g ⦃ r => r.val = targets g ⦄ := by
  apply game_catalog_refines g hb
  intro i p hp
  have h := hc i p hp
  omega

theorem targets_bound (g : Game)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 40) :
    (targets g).length ≤ 82 := by
  have h0 := creatures_bound g.seats[0].board.val
  have h1 := creatures_bound g.seats[1].board.val
  have hb0 := hb 0
  have hb1 := hb 1
  simp only [targets, List.length_append, List.length_cons, List.length_nil]
  change g.seats[0].board.val.length ≤ 40 at hb0
  change g.seats[1].board.val.length ≤ 40 at hb1
  omega

theorem creature_member (board : List Permanent) (target : Target) :
    target ∈ creatures board ↔ ∃ p ∈ board,
      ¬((p.token.isNone && decide (p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.card.val = 37)) = true) ∧ target = .Creature p.id := by
  induction board with
  | nil => simp [creatures]
  | cons p ps ih =>
    change target ∈ (if (p.token.isNone && decide (p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.card.val = 37)) = true then []
      else [.Creature p.id]) ++ creatures ps ↔ _
    by_cases h : (p.token.isNone && decide (p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.card.val = 37)) = true <;> simp [h, ih] <;> aesop

/-- Every offered creature target is legal in the state that produced the
    menu. Global object identity prevents a different permanent from masking it. -/
@[step] theorem offered_creature_legal (g : Game) (p : Permanent)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 40)
    (hc : p.card.val < 52)
    (hp : p ∈ g.seats[0].board.val ++ g.seats[1].board.val)
    (hu : ∀ p ∈ g.seats[0].board.val ++ g.seats[1].board.val,
      ∀ q ∈ g.seats[0].board.val ++ g.seats[1].board.val, p.id = q.id → p = q)
    (hn : ¬((p.token.isNone && decide (p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.card.val = 37)) = true)) :
    Game.target_legal g (.Creature p.id) ⦃ r => r = true ⦄ := by
  have unique0 : ∀ q ∈ g.seats[0].board.val, q.id = p.id → q = p := by
    intro q hq he
    exact hu q (List.mem_append_left _ hq) p hp he
  have unique1 : ∀ q ∈ g.seats[1].board.val, q.id = p.id → q = p := by
    intro q hq he
    exact hu q (List.mem_append_right _ hq) p hp he
  unfold Game.target_legal
  rcases List.mem_append.mp hp with hp0 | hp1
  · step with CombatLookup.permanent g .One p (hb 0) hp0 unique0 as ⟨found, hf⟩
    subst found
    simpa only [Mana.permanent_land_refines p hc, bind_ok, WP.spec_ok, Bool.not_eq_true, decide_eq_true_eq] using (Bool.eq_false_iff.mpr hn)
  · have u0 : ∀ q ∈ g.seats[0].board.val, ∀ r ∈ g.seats[0].board.val, q.id = r.id → q = r := by
      intro q hq r hr he
      exact hu q (List.mem_append_left _ hq) r (List.mem_append_left _ hr) he
    step with CombatLookup.permanent_total g .One p.id (hb 0) u0 as ⟨found, hf⟩
    cases hfound : found with
    | none =>
      simp only [hfound]
      step with CombatLookup.permanent g .Two p (hb 1) hp1 unique1 as ⟨found1, hf1⟩
      subst found1
      simpa only [Mana.permanent_land_refines p hc, bind_ok, WP.spec_ok, Bool.not_eq_true, decide_eq_true_eq] using (Bool.eq_false_iff.mpr hn)
    | some q =>
      simp only [hfound]
      have hfind : g.seats[0].board.val.find? (fun q => q.id == p.id) = some q := by
        simpa [TwoDeck.atPlayer, TwoDeck.player, hfound] using hf.symm
      have hq := List.mem_of_find?_eq_some hfind
      have hid : q.id = p.id := by simpa using List.find?_some hfind
      have he := unique0 q hq hid
      subst q
      simpa only [Mana.permanent_land_refines p hc, bind_ok, WP.spec_ok, Bool.not_eq_true, decide_eq_true_eq] using (Bool.eq_false_iff.mpr hn)

@[step] theorem offered_target_legal (g : Game) (target : Target)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 40)
    (hc : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 52)
    (hu : ∀ p ∈ g.seats[0].board.val ++ g.seats[1].board.val,
      ∀ q ∈ g.seats[0].board.val ++ g.seats[1].board.val, p.id = q.id → p = q)
    (hm : target ∈ targets g) :
    Game.target_legal g target ⦃ r => r = true ⦄ := by
  unfold targets at hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> simp
    · obtain ⟨p, hp, hn, rfl⟩ := (creature_member _ _).mp hm
      exact offered_creature_legal g p hb (hc 0 p hp) (List.mem_append_left _ hp) hu hn
  · obtain ⟨p, hp, hn, rfl⟩ := (creature_member _ _).mp hm
    exact offered_creature_legal g p hb (hc 1 p hp) (List.mem_append_right _ hp) hu hn

end InteractionTargetPool
