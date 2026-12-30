import CombatAllocation

open Aeneas Aeneas.Std mtg_engine

namespace SharedAssignedSum
open CombatAllocation

@[step] theorem assigned_sum (c : Combat)
    (hl : c.assigned.length ≤ 240) (hs : c.assigned_player.val + total c.assigned.val ≤ 41) :
    Game.pending_damage_loop0_loop0 c.assigned c.assigned_player 0#usize
      ⦃ r => r.val = c.assigned_player.val + total c.assigned.val ⦄ := by
  unfold Game.pending_damage_loop0_loop0
  apply loop.spec_decr_nat
    (fun x => c.assigned.length - x.2.val)
    (fun x => x.2.val ≤ c.assigned.length ∧
      x.1.val = c.assigned_player.val + total (c.assigned.val.take x.2.val))
  · rintro ⟨assigned, j⟩ ⟨hj, ha⟩
    dsimp only at hj ha
    unfold Game.pending_damage_loop0_loop0.body
    by_cases hlt : j < alloc.vec.Vec.len c.assigned
    · have hidx : j.val < c.assigned.val.length := by scalar_tac
      have hsum := total_take_le c.assigned.val (j.val + 1)
      have he : total (c.assigned.val.take (j.val + 1)) =
          total (c.assigned.val.take j.val) + c.assigned.val[j.val].val := by
        rw [List.take_add_one]
        simp [hidx, total]
      simp only [hlt, ↓reduceIte]
      step
      step
      step
      all_goals first | scalar_tac | simp_all
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hend : j.val = c.assigned.length := by scalar_tac
      simpa [hend] using ha
  · simp [total]

#print axioms assigned_sum
end SharedAssignedSum
