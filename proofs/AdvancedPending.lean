import SpellCharacteristics
import AdvancedParticipation
import AdvancedSurvivors
import CombatAllocation

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedPending
open AdvancedSurvivors CombatAllocation

theorem power_facts (c : cards.Card) (hc : c.val < 52) :
    (Mana.facts c).power.val = TwoDeck.power c.val := by
  have hf : ∀ i : Fin 52, ∀ f : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok f →
      f.power.val = TwoDeck.power i.val := by
    intro i f h
    fin_cases i <;> simp [cards.Card.facts, cards.CATALOG, Array.index_usize] at h <;>
      subst f <;> decide +kernel
  exact hf ⟨c.val, hc⟩ (Mana.facts c) (Mana.catalog_facts_refines c hc)

def pending (g : Game) (c : Combat) : Bool :=
  ((board g g.active).val.find? (fun p => p.id == c.attacker)).any (fun p =>
    AdvancedParticipation.eligible g p && !c.blockers.val.isEmpty &&
      decide (c.assigned_player.val + total c.assigned.val < ((TwoDeck.power p.card.val : Int) + p.temporary.power.val).toNat))

def Next (g : Game) (r : Option Usize) : Prop :=
  match r with
  | none => ∀ c ∈ g.combat.val, pending g c = false
  | some i => i.val < g.combat.val.length ∧
      ∃ c, g.combat.val[i.val]? = some c ∧ pending g c = true ∧
        ∀ j < i.val, ∀ d, g.combat.val[j]? = some d → pending g d = false

theorem prior_extend (g : Game) (i : Nat) (c : Combat) (hi : i < g.combat.val.length)
    (hc : c = g.combat.val[i]) (hn : pending g c = false)
    (hp : ∀ j < i, ∀ d, g.combat.val[j]? = some d → pending g d = false) :
    ∀ j < i + 1, ∀ d, g.combat.val[j]? = some d → pending g d = false := by
  intro j hj d hd
  by_cases he : j = i
  · subst j
    have heq : d = c := by simpa [List.getElem?_eq_getElem hi, hc] using hd.symm
    simpa [heq] using hn
  · exact hp j (by omega) d hd

@[step] theorem checked (g : Game) (hcs : g.combat.length ≤ 40)
    (hb : (board g g.active).length ≤ 40)
    (hu : ∀ p ∈ (board g g.active).val, ∀ q ∈ (board g g.active).val, p.id = q.id → p = q)
    (hc : ∀ p ∈ (board g g.active).val, p.card.val < 52)
    (hpower : ∀ p ∈ (board g g.active).val,
      (Mana.facts p.card).power.val ≤ 32767 ∧
      -32768 ≤ ((Mana.facts p.card).power.val : Int) + p.temporary.power.val ∧
      ((Mana.facts p.card).power.val : Int) + p.temporary.power.val ≤ 32767)
    (hassign : ∀ c ∈ g.combat.val, c.assigned.length ≤ 40 ∧ c.assigned_player.val + total c.assigned.val ≤ 23) :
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
      step with assigned_sum c (hassign c hcm).1 (hassign c hcm).2 as ⟨assigned, hsum⟩
      step with CombatLookup.permanent_total g g.active c.attacker hb hu as ⟨found, hf⟩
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
        rw [AdvancedParticipation.deals_damage g p (hc p hp)]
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
            step with SpellCharacteristics.combat_power_refines p (Mana.facts p.card)
              (Mana.catalog_facts_refines p.card (hc p hp)) (hpower p hp).1 (hpower p hp).2 as ⟨power, hpowerEq⟩
            by_cases hmore : assigned < power
            · simp only [hmore, ↓reduceIte, WP.spec_ok]
              refine ⟨hidx, c, by simp [hidx, hce], ?_, hprior⟩
              have hm : c.assigned_player.val + total c.assigned.val < ((TwoDeck.power p.card.val : Int) + p.temporary.power.val).toNat := by
                rw [← hsum, ← power_facts p.card (hc p hp), ← hpowerEq]; scalar_tac
              simp [pending, hfind, he, hempty]; omega
            · simp only [hmore, ↓reduceIte]
              have hm : ¬c.assigned_player.val + total c.assigned.val < ((TwoDeck.power p.card.val : Int) + p.temporary.power.val).toNat := by
                rw [← hsum, ← power_facts p.card (hc p hp), ← hpowerEq]; scalar_tac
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

end AdvancedPending
