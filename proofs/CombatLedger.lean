import CombatSnapshot
import AdvancedAccumulate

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
    (n k : Nat) (hn : n < c.blockers.val.length) : point g c n k ≤ 46 := by
  have he := (h.references c hc).1
  have hn' : n < c.assigned.val.length := by change c.assigned.val.length = c.blockers.val.length at he; omega
  have ha := assigned_point h c hc n hn'
  have hb := blocker_power h c hc c.blockers.val[n] (List.getElem_mem hn)
  unfold point
  simp only [getElem!_pos c.blockers.val n hn, getElem!_pos c.assigned.val n hn']
  split_ifs <;> omega

theorem contribution_bound {g} (h : Domain g) (c : Combat) (hc : c ∈ g.combat.val)
    (n k : Nat) (hn : n ≤ c.blockers.val.length) : contribution g c n k ≤ 46*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := point_bound h c hc n k (by omega)
    have hi := ih (by omega)
    rw [contribution_succ]
    omega

theorem amount_set (a : Array U16 240#usize) (i : Usize) (v : U16) (k : Nat)
    (hi : i.val < 80) (hk : k < 80) :
    amount (a.set i v) k = if i.val = k then v.val else amount a k := by
  have hk' : k < a.val.length := by scalar_tac
  have hks : k < (a.val.set i.val v).length := by simpa using hk'
  simp only [amount, Array.set_val_eq, getElem!_pos a.val k hk', getElem!_pos (a.val.set i.val v) k hks, List.getElem_set]
  split <;> rfl

theorem amount_add (a : Array U16 240#usize) (i : Usize) (v : U16) (x k : Nat)
    (hi : i.val < 80) (hk : k < 80) (hv : v.val = amount a i.val + x) :
    amount (a.set i v) k = amount a k + (if i.val = k then x else 0) := by
  rw [amount_set a i v k hi hk]
  split_ifs with he
  · simpa [he] using hv
  · simp

open AdvancedLedger AdvancedEvents AdvancedAccumulate in
/-- Actual shared event-ledger loop, including both controllers' lifelink and
    step-specific participation. The pure contribution arithmetic above is the
    ordinary single-step special case, not this runtime specification. -/
@[step] theorem blockers_loop (g : Game) (h : AdvancedAccumulate.Domain g) (c : Combat) (a : Permanent)
    (ha : a.card.val < 52) (hid : a.id.val < 80)
    (hl : c.blockers.length ≤ 40) (he : c.assigned.length = c.blockers.length)
    (hs : ∀ n (hn : n < c.assigned.val.length), (c.assigned.val[n]'hn).val ≤ 23)
    (initial : DamageLedger) (b : Nat) (hb : Bounded (abstract initial) b) (hbmax : b ≤ 45000) :
    Game.resolve_damage_step_loop0_loop0 g.seats g.active g.actor g.turn g.phase g.rng g.next_id
      g.land_played g.priority_point g.mana g.stack g.triggers g.priority g.combat g.first_damage_step g.early_participants g.kept g.declarations
      g.mulligans g.bottom g.outcome initial
      (match g.active with | .One => 0#usize | .Two => 1#usize)
      (match Foundation.other g.active with | .One => 0#usize | .Two => 1#usize)
      c.blockers c.assigned a (SpellCharacteristics.grants (Keywords.characteristics a.card.val) a.temporary.grants)
      (AdvancedParticipation.eligible g a) 0#usize ⦃ r =>
      abstract r = record (abstract initial) (events g c a c.blockers.length) ∧
      Bounded (abstract r) (b + 46*c.blockers.length) ⦄ :=
  AdvancedAccumulate.blockers g h c a ha hid hl he hs initial b hb hbmax

end CombatLedger
