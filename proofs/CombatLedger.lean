import CombatSnapshot

open Aeneas Aeneas.Std mtg_engine

namespace CombatLedger
open CombatSnapshot CombatMark

def point (g : Game) (c : Combat) (n k : Nat) : Nat :=
  (if (c.blockers.val[n]!).val = k then (c.assigned.val[n]!).val else 0) +
  (if c.attacker.val = k then powerAt g (Foundation.other g.active) c.blockers.val[n]! else 0)

def contribution (g : Game) (c : Combat) (n k : Nat) : Nat :=
  ((List.range n).map (fun j => point g c j k)).sum

@[simp] theorem contribution_zero (g : Game) (c : Combat) (k : Nat) : contribution g c 0 k = 0 := by
  simp [contribution]

theorem contribution_succ (g : Game) (c : Combat) (n k : Nat) :
    contribution g c (n+1) k = contribution g c n k + point g c n k := by
  simp [contribution, List.range_succ]

theorem point_bound {g} (h : Domain g) (c : Combat) (hc : c ∈ g.combat.val)
    (n k : Nat) (hn : n < c.blockers.val.length) : point g c n k ≤ 10 := by
  have he := (h.references c hc).1
  have hn' : n < c.assigned.val.length := by change c.assigned.val.length = c.blockers.val.length at he; omega
  have ha := assigned_point h c hc n hn'
  have hb := blocker_power h c hc c.blockers.val[n] (List.getElem_mem hn)
  unfold point
  simp only [getElem!_pos c.blockers.val n hn, getElem!_pos c.assigned.val n hn']
  split_ifs <;> omega

theorem contribution_bound {g} (h : Domain g) (c : Combat) (hc : c ∈ g.combat.val)
    (n k : Nat) (hn : n ≤ c.blockers.val.length) : contribution g c n k ≤ 10*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := point_bound h c hc n k (by omega)
    have hi := ih (by omega)
    rw [contribution_succ]
    omega

theorem amount_set (a : Array U16 80#usize) (i : Usize) (v : U16) (k : Nat)
    (hi : i.val < 80) (hk : k < 80) :
    amount (a.set i v) k = if i.val = k then v.val else amount a k := by
  have hk' : k < a.val.length := by scalar_tac
  have hks : k < (a.val.set i.val v).length := by simpa using hk'
  simp only [amount, Array.set_val_eq, getElem!_pos a.val k hk', getElem!_pos (a.val.set i.val v) k hks, List.getElem_set]
  split <;> rfl

theorem amount_add (a : Array U16 80#usize) (i : Usize) (v : U16) (x k : Nat)
    (hi : i.val < 80) (hk : k < 80) (hv : v.val = amount a i.val + x) :
    amount (a.set i v) k = amount a k + (if i.val = k then x else 0) := by
  rw [amount_set a i v k hi hk]
  split_ifs with he
  · simpa [he] using hv
  · simp

@[step] theorem blockers_loop (g : Game) (h : Domain g) (c : Combat) (hc : c ∈ g.combat.val)
    (initial : Array U16 80#usize) (hinit : ∀ k < 80, amount initial k ≤ 16000) :
    Game.advance_damage_loop0_loop0 g.seats g.active g.actor g.turn g.phase g.rng g.next_id
      g.land_played g.combat g.kept g.declarations g.mulligans g.bottom g.outcome
      initial c.attacker c.blockers c.assigned 0#usize ⦃ r =>
      ∀ k < 80, amount r k = amount initial k + contribution g c c.blockers.length k ⦄ := by
  have href := h.references c hc
  have hlen : c.assigned.val.length = c.blockers.val.length := href.1
  have hclen : c.blockers.val.length ≤ 40 := href.2.1
  have haid := href.2.2.1
  unfold Game.advance_damage_loop0_loop0
  apply loop.spec_decr_nat
    (fun x => c.blockers.length - x.2.val)
    (fun x => x.2.val ≤ c.blockers.length ∧
      ∀ k < 80, amount x.1 k = amount initial k + contribution g c x.2.val k)
  · rintro ⟨damage, j⟩ ⟨hj, hledger⟩
    dsimp only at hj hledger
    unfold Game.advance_damage_loop0_loop0.body
    by_cases hlt : j < alloc.vec.Vec.len c.blockers
    · have hidx : j.val < c.blockers.val.length := by scalar_tac
      have hassign : j.val < c.assigned.val.length := by omega
      simp only [hlt, ↓reduceIte]
      step as ⟨bid, hbid⟩
      step as ⟨assigned, hassigned⟩
      have hbm : bid ∈ c.blockers.val := by rw [hbid]; exact List.getElem_mem _
      obtain ⟨p,hp,hpid⟩ := href.2.2.2 bid hbm
      have hbidbound : bid.val < 80 := by rw [← hpid]; exact h.ids _ p hp
      have hassignedbound : assigned.val ≤ 5 := by simpa [hassigned] using assigned_point h c hc j.val hassign
      have hcurrent : ∀ k < 80, amount damage k ≤ 16400 := by
        intro k hk
        have hs := contribution_bound h c hc j.val k (by scalar_tac)
        have hb := hinit k hk
        have he := hledger k hk
        have hj' : j.val ≤ 40 := by scalar_tac
        omega
      step with UScalar.cast_inBounds_spec as ⟨bi, hbi⟩
      step as ⟨oldB, holdB⟩
      have holdBval : oldB.val = amount damage bid.val := by simp [amount, holdB, hbi, hbidbound]
      have hsafeB := hcurrent bid.val hbidbound
      step as ⟨newB, hnewB⟩
      step as ⟨damage1, hd1⟩
      have hfirst : ∀ k < 80, amount damage1 k = amount damage k + (if bid.val = k then assigned.val else 0) := by
        intro k hk
        rw [hd1]
        simpa [hbi] using amount_add damage bi newB assigned.val k (by scalar_tac) hk (by simpa [hbi, holdBval] using hnewB)
      rw [Foundation.player_other_refines]
      simp only [bind_ok]
      rw [← hpid]
      step with CombatLookup.permanent g (Foundation.other g.active) p (h.boards _) hp
        (fun q hq hqid => h.unique_boards _ q hq p hp hqid) as ⟨o, ho⟩
      simp only [ho, core.option.Option.unwrap, Result.ofOption, bind_ok]
      rw [Mana.facts_refines p.card (h.cards _ p hp)]
      simp only [bind_ok]
      have hpval : (Mana.facts p.card).power.val = powerAt g (Foundation.other g.active) bid := by
        rw [← hpid, power_lookup h _ p hp, (CombatPending.power_facts p.card (h.cards _ p hp)).1]
      have hpowerbound : (Mana.facts p.card).power.val ≤ 5 := by
        rw [hpval]; exact blocker_power h c hc bid hbm
      step with UScalar.cast_inBounds_spec as ⟨ai, hai⟩
      step as ⟨oldA, holdA⟩
      have holdAval : oldA.val = amount damage1 c.attacker.val := by simp [amount, holdA, hai, haid]
      have hfirstA := hfirst c.attacker.val haid
      have hsafeA := hcurrent c.attacker.val haid
      have haold : oldA.val ≤ 16405 := by split_ifs at hfirstA <;> omega
      step as ⟨newA, hnewA⟩
      step as ⟨damage2, hd2⟩
      have hsecond : ∀ k < 80, amount damage2 k = amount damage1 k +
          (if c.attacker.val = k then powerAt g (Foundation.other g.active) bid else 0) := by
        intro k hk
        rw [hd2]
        simpa [hai, hpval] using amount_add damage1 ai newA (Mana.facts p.card).power.val k
          (by scalar_tac) hk (by simpa [hai, holdAval] using hnewA)
      step as ⟨next, hnext⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro k hk
      rw [hnext, contribution_succ, hsecond k hk, hfirst k hk, hledger k hk]
      simp only [point, getElem!_pos c.blockers.val j.val hidx, getElem!_pos c.assigned.val j.val hassign, ← hbid, ← hassigned]
      omega
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have he : j.val = c.blockers.length := by scalar_tac
      simpa [he] using hledger
  · simp

end CombatLedger
