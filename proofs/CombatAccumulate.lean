import CombatLedger

open Aeneas Aeneas.Std mtg_engine

namespace CombatAccumulate
open CombatSnapshot CombatMark CombatLedger

def hits (g : Game) (n k : Nat) : Nat :=
  ((g.combat.val.take n).map (fun c => contribution g c c.blockers.length k)).sum

def face (g : Game) (n : Nat) : Nat :=
  ((g.combat.val.take n).map (fun c => if c.blocked then 0 else powerAt g g.active c.attacker)).sum

theorem hits_succ (g : Game) (n k : Nat) (hn : n < g.combat.val.length) :
    hits g (n+1) k = hits g n k + contribution g g.combat.val[n] g.combat.val[n].blockers.length k := by
  unfold hits
  rw [List.take_add_one]
  simp only [List.getElem?_eq_getElem hn, Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]

theorem face_succ (g : Game) (n : Nat) (hn : n < g.combat.val.length) :
    face g (n+1) = face g n + (if g.combat.val[n].blocked then 0 else powerAt g g.active g.combat.val[n].attacker) := by
  unfold face
  rw [List.take_add_one]
  simp only [List.getElem?_eq_getElem hn, Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]

theorem hits_bound {g} (h : Domain g) (n k : Nat) (hn : n ≤ g.combat.val.length) :
    hits g n k ≤ 400*n := by
  induction n with
  | zero => simp [hits]
  | succ n ih =>
    have hb := contribution_bound h g.combat.val[n] (List.getElem_mem (by omega))
      g.combat.val[n].blockers.length k (by rfl)
    have hl := (h.references g.combat.val[n] (List.getElem_mem (by omega))).2.1
    have hi := ih (by omega)
    rw [hits_succ g n k (by omega)]
    change g.combat.val[n].blockers.val.length ≤ 40 at hl
    change contribution g g.combat.val[n] g.combat.val[n].blockers.length k ≤ 10*g.combat.val[n].blockers.val.length at hb
    omega

theorem attacker_power {g} (h : Domain g) (c : Combat) (hc : c ∈ g.combat.val) :
    powerAt g g.active c.attacker ≤ 5 := by
  obtain ⟨p,hp,hid,hcard,_⟩ := h.attackers c hc
  rw [← hid, power_lookup h _ p hp]
  exact (CombatPending.power_facts p.card hcard).2

theorem face_bound {g} (h : Domain g) (n : Nat) (hn : n ≤ g.combat.val.length) :
    face g n ≤ 5*n := by
  induction n with
  | zero => simp [face]
  | succ n ih =>
    have hb := attacker_power h g.combat.val[n] (List.getElem_mem (by omega))
    have hi := ih (by omega)
    rw [face_succ g n (by omega)]
    split_ifs <;> omega

@[step] theorem accumulate (g : Game) (h : Domain g) :
    Game.advance_damage_loop0 g (Array.repeat 80#usize 0#u16) 0#u16 0#usize ⦃ r =>
      r.1 = g.seats ∧ r.2.1 = g.active ∧ r.2.2.1 = g.actor ∧ r.2.2.2.1 = g.turn ∧
      r.2.2.2.2.1 = g.rng ∧ r.2.2.2.2.2.1 = g.next_id ∧ r.2.2.2.2.2.2.1 = g.land_played ∧
      r.2.2.2.2.2.2.2.1 = g.kept ∧ r.2.2.2.2.2.2.2.2.1 = g.declarations ∧
      r.2.2.2.2.2.2.2.2.2.1 = g.mulligans ∧ r.2.2.2.2.2.2.2.2.2.2.1 = g.bottom ∧
      r.2.2.2.2.2.2.2.2.2.2.2.1 = g.outcome ∧
      (∀ k < 80, amount r.2.2.2.2.2.2.2.2.2.2.2.2.1 k = hits g g.combat.length k) ∧
      r.2.2.2.2.2.2.2.2.2.2.2.2.2.val = face g g.combat.length ⦄ := by
  unfold Game.advance_damage_loop0
  apply loop.spec_decr_nat
    (fun x => g.combat.length - x.2.2.val)
    (fun x => x.2.2.val ≤ g.combat.length ∧
      (∀ k < 80, amount x.1 k = hits g x.2.2.val k) ∧ x.2.1.val = face g x.2.2.val)
  · rintro ⟨damage, f, j⟩ ⟨hj, hd, hf⟩
    dsimp only at hj hd hf
    unfold Game.advance_damage_loop0.body
    by_cases hlt : j < alloc.vec.Vec.len g.combat
    · have hidx : j.val < g.combat.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨c, hc⟩
      have hcm : c ∈ g.combat.val := by rw [hc]; exact List.getElem_mem _
      step with CombatMenus.clone_combat c as ⟨c1, hc1⟩
      subst c1
      obtain ⟨p,hp,hpid,hcard,_⟩ := h.attackers c hcm
      rw [← hpid]
      step with CombatLookup.permanent g g.active p (h.boards _) hp
        (fun q hq hqid => h.unique_boards _ q hq p hp hqid) as ⟨o, ho⟩
      simp only [ho, core.option.Option.unwrap, Result.ofOption, bind_ok]
      rw [Mana.facts_refines p.card hcard]
      simp only [bind_ok]
      have hpval : (Mana.facts p.card).power.val = powerAt g g.active c.attacker := by
        rw [← hpid, power_lookup h _ p hp, (CombatPending.power_facts p.card hcard).1]
      have hfb := face_bound h j.val (by scalar_tac)
      have hj40 : j.val ≤ 40 := by have := h.combat_bound; scalar_tac
      have hpb := attacker_power h c hcm
      have hface : (if c.blocked then Result.ok f else f + (Mana.facts p.card).power) ⦃ r =>
          r.val = f.val + (if c.blocked then 0 else powerAt g g.active c.attacker) ⦄ := by
        cases c.blocked <;> simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        · step as ⟨r, hr⟩; simpa [hpval] using hr
        · omega
      step with hface as ⟨f1, hf1⟩
      have hb : ∀ k < 80, amount damage k ≤ 16000 := by
        intro k hk
        have hh := hits_bound h j.val k (by scalar_tac)
        rw [hd k hk]; omega
      rw [hpid]
      step with blockers_loop g h c hcm damage hb as ⟨damage1, hd1⟩
      step as ⟨next, hnext⟩
      refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
      · intro k hk
        rw [hd1 k hk, hd k hk, hnext, hits_succ g j.val k hidx, ← hc]
      · rw [hnext, face_succ g j.val hidx, ← hc]
        omega
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have he : j.val = g.combat.length := by scalar_tac
      simp only [← he, hf, and_self, true_and]
      exact ⟨hd, trivial⟩
  · refine ⟨by simp, ?_, by simp [face]⟩
    intro k hk
    change ((List.replicate 80 0#u16)[k]!).val = 0
    rw [getElem!_pos (List.replicate 80 0#u16) k (by simpa using hk)]
    rw [List.getElem_replicate]
    rfl

end CombatAccumulate
