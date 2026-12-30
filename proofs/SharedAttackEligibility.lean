import Keywords
import Mana

open Aeneas Aeneas.Std mtg_engine
namespace SharedAttackEligibility

@[step] theorem used (g : Game) (id : U8) (hb : g.combat.length ≤ 240) :
    Game.attacker_used g id ⦃ r => r = decide (id ∈ g.combat.val.map Combat.attacker) ⦄ := by
  unfold Game.attacker_used Game.attacker_used_loop
  apply loop.spec_decr_nat
    (fun i => g.combat.length - i.val)
    (fun i => i.val ≤ g.combat.length ∧
      ∀ j, j < i.val → ∀ h : j < g.combat.val.length, g.combat.val[j].attacker ≠ id)
  · intro i ⟨hi, hprior⟩
    unfold Game.attacker_used_loop.body
    by_cases hlt : i < alloc.vec.Vec.len g.combat
    · have hidx : i.val < g.combat.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨c, hc⟩
      by_cases hm : c.attacker = id
      · simp only [hm, ↓reduceIte, WP.spec_ok]
        exact (decide_eq_true (List.mem_map.mpr ⟨c, by rw [hc]; exact List.getElem_mem _, hm⟩)).symm
      · simp only [hm, ↓reduceIte]
        step
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        intro j hj hjb
        by_cases he : j = i.val
        · subst j; simpa [hc] using hm
        · apply hprior j (by scalar_tac) hjb
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hn : id ∉ g.combat.val.map Combat.attacker := by
        intro mem
        obtain ⟨c, hc, hm⟩ := List.mem_map.mp mem
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
        exact hprior j (by scalar_tac) hj hm
      simp [hn]
  · simp

end SharedAttackEligibility
