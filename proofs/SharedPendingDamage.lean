import AdvancedPending
import SharedAssignedSum
import SharedLookup
import SharedCombatParticipation

open Aeneas Aeneas.Std mtg_engine
namespace SharedPendingDamage
noncomputable section
open AdvancedPending AdvancedSurvivors CombatAllocation

@[step] theorem checked (g : Game) (hcs : g.combat.length ≤ 240)
    (hb : (board g g.active).length ≤ 240)
    (hu : ∀ p ∈ (board g g.active).val, ∀ q ∈ (board g g.active).val, p.id = q.id → p = q)
    (hc : ∀ p ∈ (board g g.active).val, p.card.val < 60)
    (hpower : ∀ p ∈ (board g g.active).val,
      PermanentPower.Bounds p)
    (hassign : ∀ c ∈ g.combat.val, c.assigned.length ≤ 240 ∧ c.assigned_player.val + total c.assigned.val ≤ 41) :
    Game.pending_damage g ⦃ r => Next g r ⦄ := by
  unfold Game.pending_damage Game.pending_damage_loop0
  apply loop.spec_decr_nat
    (fun i => g.combat.length - i.val)
    (fun i => i.val ≤ g.combat.length ∧
      ∀ j < i.val, ∀ c, g.combat.val[j]? = some c → pending g c = false)
  · intro i ⟨hi, hprior⟩
    unfold Game.pending_damage_loop0.body
    by_cases hlt : i < alloc.vec.Vec.len g.combat
    · have hidx : i.val < g.combat.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨c, hce⟩
      have hcm : c ∈ g.combat.val := by rw [hce]; exact List.getElem_mem _
      step with CombatMenus.clone_combat c as ⟨copy, hcopy⟩
      subst copy
      step with SharedAssignedSum.assigned_sum c (hassign c hcm).1 (hassign c hcm).2 as ⟨assigned, hsum⟩
      step with SharedLookup.permanent_total g g.active c.attacker hb hu as ⟨found, hf⟩
      simp only [hf]
      cases hfind : (board g g.active).val.find? (fun p => p.id == c.attacker) with
      | none =>
        simp only [show (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val.find? (fun p => p.id == c.attacker) = none from hfind, bind_ok]
        step as ⟨next, hn⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hn]
        exact prior_extend g i.val c hidx hce (by simp [pending, hfind]) hprior
      | some p =>
        have hp : p ∈ (board g g.active).val := List.mem_of_find?_eq_some hfind
        simp only [show (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val.find? (fun p => p.id == c.attacker) = some p from hfind, bind_ok]
        rw [SharedCombatParticipation.deals_damage g p (hc p hp)]
        simp only [bind_ok]
        by_cases he : AdvancedParticipation.eligible g p = true
        · simp only [he, ↓reduceIte, alloc.vec.Vec.is_empty, bind_ok]
          by_cases hempty : c.blockers.val = []
          · have hz : c.blockers.length = 0 := by change c.blockers.val.length = 0; simp [hempty]
            simp only [hz, decide_true, ↓reduceIte]
            step as ⟨next, hn⟩
            refine ⟨by scalar_tac, ?_, by scalar_tac⟩
            rw [hn]
            exact prior_extend g i.val c hidx hce (by simp [pending, hfind, hempty]) hprior
          · have hz : c.blockers.length ≠ 0 := by change c.blockers.val.length ≠ 0; simpa using hempty
            simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
            step with PermanentPower.combat p (by have := hc p hp; omega) (hpower p hp) as ⟨power, hpowerEq⟩
            by_cases hmore : assigned < power
            · simp only [hmore, ↓reduceIte, WP.spec_ok]
              refine ⟨hidx, c, by simp [hidx, hce], ?_, hprior⟩
              have hm : c.assigned_player.val + total c.assigned.val < (PermanentPower.effective p).toNat := by
                rw [← hsum, ← hpowerEq]; scalar_tac
              simp [pending, hfind, he, hempty]; omega
            · simp only [hmore, ↓reduceIte]
              have hm : ¬c.assigned_player.val + total c.assigned.val < (PermanentPower.effective p).toNat := by
                rw [← hsum, ← hpowerEq]; scalar_tac
              step as ⟨next, hn⟩
              refine ⟨by scalar_tac, ?_, by scalar_tac⟩
              rw [hn]
              exact prior_extend g i.val c hidx hce (by simp [pending, hfind]; omega) hprior
        · simp only [he, Bool.false_eq_true, ↓reduceIte]
          step as ⟨next, hn⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [hn]
          exact prior_extend g i.val c hidx hce (by simp [pending, hfind, he]) hprior
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      intro c hc
      obtain ⟨j, hj, hjc⟩ := List.getElem_of_mem hc
      exact hprior j (by scalar_tac) c (by simp [hj, hjc])
  · simp

#print axioms checked
end
end SharedPendingDamage
