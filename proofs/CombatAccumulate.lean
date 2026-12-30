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
    hits g n k ≤ 1840*n := by
  induction n with
  | zero => simp [hits]
  | succ n ih =>
    have hb := contribution_bound h g.combat.val[n] (List.getElem_mem (by omega))
      g.combat.val[n].blockers.length k (by rfl)
    have hl := (h.references g.combat.val[n] (List.getElem_mem (by omega))).2.1
    have hi := ih (by omega)
    rw [hits_succ g n k (by omega)]
    change g.combat.val[n].blockers.val.length ≤ 40 at hl
    change contribution g g.combat.val[n] g.combat.val[n].blockers.length k ≤ 46*g.combat.val[n].blockers.val.length at hb
    omega

theorem attacker_power {g} (h : Domain g) (c : Combat) (hc : c ∈ g.combat.val) :
    powerAt g g.active c.attacker ≤ 23 := by
  obtain ⟨p,hp,hid,hcard,_⟩ := h.attackers c hc
  rw [← hid, power_lookup h _ p hp]
  have base := (CombatPending.power_facts p.card hcard).2
  have temp := h.temporary_at g.active p hp
  have physical := h.physical g.active p hp
  have counters := h.counters g.active p hp
  simp only [TwoDeck.combatPower,TwoDeck.permanent,SpellTemporaryBounds.Stats,physical,counters,Option.isSome_none,Bool.false_eq_true,ite_false,Int.natCast_zero,Int.add_zero] at *
  omega

theorem face_bound {g} (h : Domain g) (n : Nat) (hn : n ≤ g.combat.val.length) :
    face g n ≤ 23*n := by
  induction n with
  | zero => simp [face]
  | succ n ih =>
    have hb := attacker_power h g.combat.val[n] (List.getElem_mem (by omega))
    have hi := ih (by omega)
    rw [face_succ g n (by omega)]
    split_ifs <;> omega

open AdvancedLedger AdvancedEvents AdvancedAccumulate in
/-- All combatants contribute to one simultaneous damage ledger before any
    state-based removal. -/
@[step] theorem accumulate (g : Game) (h : AdvancedAccumulate.Domain g) (hc : g.combat.length ≤ 24)
    (hentries : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40 ∧
      c.assigned.length = c.blockers.length ∧ c.assigned_player.val ≤ 23 ∧
      ∀ n (hn : n < c.assigned.val.length), (c.assigned.val[n]'hn).val ≤ 23)
    (initial : DamageLedger) (hinit : Bounded (abstract initial) 0) :
    Game.resolve_damage_step_loop0 g.seats g.active g.actor g.turn g.phase g.rng g.next_id
      g.land_played g.priority_point g.mana g.stack g.triggers g.priority g.combat g.first_damage_step g.early_participants g.kept g.declarations
      g.mulligans g.bottom g.outcome initial
      (match g.active with | .One => 0#usize | .Two => 1#usize)
      (match Foundation.other g.active with | .One => 0#usize | .Two => 1#usize) 0#usize ⦃ r =>
      abstract r = record (abstract initial) (allEvents g g.combat.length) ∧
      Bounded (abstract r) (1863*g.combat.length) ⦄ :=
  AdvancedAccumulate.accumulate g h hc hentries initial hinit

end CombatAccumulate
