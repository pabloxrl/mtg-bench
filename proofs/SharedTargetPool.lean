import InteractionTargetPool

open Aeneas Aeneas.Std mtg_engine
namespace SharedTargetPool
open InteractionTargetPool

@[step] theorem append_refines (board : Slice Permanent) (targets : alloc.vec.Vec Target)
    (hb : board.length ≤ 240) (ht : targets.length + board.length < Usize.max)
    (hc : ∀ p ∈ board.val, p.card.val < 60) :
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
      rw [Mana.expanded_permanent_land_refines p (hc p (by rw [hp]; exact List.getElem_mem _))]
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

@[step] theorem game_catalog_refines (g : Game)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 240)
    (hc : ∀ i : Fin 2, ∀ p ∈ g.seats[i.val].board.val, p.card.val < 60) :
    Game.damage_targets g ⦃ r => r.val = targets g ⦄ := by
  unfold Game.damage_targets
  step as ⟨r0, hr0⟩
  step as ⟨r1, hr1⟩
  have hrlen : r1.length = 2 := by simp [hr1, hr0]
  step as ⟨s0, hs0⟩
  have h0 : s0.board.length ≤ 240 := by simpa [hs0] using hb 0
  simp only [alloc.vec.Vec.deref, bind_ok]
  step with append_refines as ⟨first, hf⟩
  all_goals try (simpa [hs0] using hb 0)
  all_goals try (simpa [hs0] using hc 0)
  all_goals try scalar_tac
  have hflen : first.length ≤ 242 := by
    have h := creatures_bound s0.board.val
    simp only [alloc.vec.Vec.length, hf, List.length_append, Slice.from_val] at *
    omega
  step as ⟨s1, hs1⟩
  have h1 : s1.board.length ≤ 240 := by simpa [hs1] using hb 1
  have hfbound := creatures_bound s0.board.val
  step with append_refines as ⟨second, hs⟩
  all_goals try (simpa [hs1] using hb 1)
  all_goals try (simpa [hs1] using hc 1)
  all_goals try (simp_all only [alloc.vec.Vec.length, Slice.from_val, List.length_append,
    List.length_cons, List.length_nil]; scalar_tac)
  simp_all [targets, List.append_assoc]

theorem targets_bound (g : Game)
    (hb : ∀ i : Fin 2, g.seats[i.val].board.length ≤ 240) :
    (targets g).length ≤ 482 := by
  have h0 := creatures_bound g.seats[0].board.val
  have h1 := creatures_bound g.seats[1].board.val
  have hb0 := hb 0
  have hb1 := hb 1
  simp only [targets, List.length_append, List.length_cons, List.length_nil]
  change g.seats[0].board.val.length ≤ 240 at hb0
  change g.seats[1].board.val.length ≤ 240 at hb1
  omega


#print axioms game_catalog_refines
#print axioms targets_bound
end SharedTargetPool
