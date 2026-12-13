import CombatSnapshot

open Aeneas Aeneas.Std mtg_engine

namespace CombatAssignMenu
open CombatPending CombatMenus

def Menu (g : Game) (actions : List Action) : Prop :=
  (Next g none ∧ actions = [.Concede]) ∨
  ∃ (i : Usize) (c : Combat), Next g (some i) ∧ g.combat.val[i.val]? = some c ∧
    actions = c.blockers.val.map (fun b => Action.Assign c.attacker b) ++ [.Concede]

@[step] theorem menu (g : Game) (h : CombatSnapshot.Domain g)
    (hp : g.phase = .Damage) (ho : g.outcome = none) :
    Game.legal_actions g ⦃ r => Menu g r.val ⦄ := by
  unfold Game.legal_actions
  simp only [ho, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rw [OpeningTransition.player_index_exact]
  simp only [bind_ok]
  have hb := OpeningTransition.actor_index_bound g.actor
  step
  simp only [hp]
  step with pending_domain h.toDomain as ⟨pending, hn⟩
  cases pending with
  | none =>
    simp only
    step
    left
    exact ⟨hn, by simp_all⟩
  | some i =>
    obtain ⟨hi,c,hc,hpending,hfirst⟩ := hn
    have hcm : c ∈ g.combat.val := List.mem_of_getElem? hc
    simp only
    step as ⟨found, hfound⟩
    have he : found = c := by
      rw [List.getElem?_eq_getElem hi] at hc
      exact hfound.trans (Option.some.inj hc)
    rw [he]
    step with assignment_loop c (h.references c hcm).2.1 as ⟨actions, ha⟩
    have hlen : actions.length ≤ 40 := by
      change actions.val.length ≤ 40
      rw [ha, List.length_map]
      exact (h.references c hcm).2.1
    step as ⟨result, hr⟩
    right
    refine ⟨i,c,⟨hi,c,hc,hpending,hfirst⟩,hc,?_⟩
    simp_all

@[step] theorem blocker_index (c : Combat) (id : U8) (hb : c.blockers.length ≤ 40)
    (hm : id ∈ c.blockers.val) :
    Game.apply_loop3 id c 0#usize ⦃ r =>
      r.1 = c.attacker ∧ r.2.1 = c.blockers ∧ r.2.2.1 = c.blocked ∧ r.2.2.2.1 = c.assigned ∧
      r.2.2.2.2.val < c.blockers.val.length ∧ c.blockers.val[r.2.2.2.2.val]? = some id ⦄ := by
  obtain ⟨n,hn,he⟩ := List.getElem_of_mem hm
  unfold Game.apply_loop3
  apply loop.spec_decr_nat (fun i => c.blockers.length - i.val) (fun i => i.val ≤ n)
  · intro i hi
    unfold Game.apply_loop3.body
    have hidx : i.val < c.blockers.val.length := by omega
    step as ⟨bid,hbid⟩
    by_cases hid : bid = id
    · simp only [hid, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      refine ⟨trivial,trivial,trivial,trivial,hidx,?_⟩
      simp only [List.getElem?_eq_getElem hidx]
      rw [← hbid, hid]
    · have hbool : (bid != id) = true := by simpa using hid
      simp only [hbool, ↓reduceIte]
      have hne : i.val ≠ n := by
        intro hh
        apply hid
        simpa [hbid, hh] using he
      step
      constructor <;> scalar_tac
  · simp

end CombatAssignMenu
