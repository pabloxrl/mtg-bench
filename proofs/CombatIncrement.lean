import CombatAssignMenu

open Aeneas Aeneas.Std mtg_engine

namespace CombatIncrement
open CombatSnapshot CombatAllocation

theorem domain_update {g : Game} (h : Domain g) (i : Usize) (c : Combat)
    (hc : c ∈ g.combat.val) (assigned : alloc.vec.Vec U16)
    (hlen : assigned.length = c.assigned.length)
    (hsum : c.assigned_player.val + total assigned.val ≤ CombatPending.attackPower g c.attacker) :
    Domain {g with combat := g.combat.set i {c with assigned}} := by
  have hatt : ∀ d ∈ (g.combat.set i {c with assigned}).val,
      ∃ p ∈ CombatPending.board g, p.id = d.attacker ∧ p.card.val < 52 ∧
        d.assigned_player.val + total d.assigned.val ≤ TwoDeck.combatPower (TwoDeck.permanent p) := by
    intro d hd
    simp only [alloc.vec.Vec.set_val_eq] at hd
    rcases List.mem_or_eq_of_mem_set hd with hd | rfl
    · exact h.attackers d hd
    · obtain ⟨p,hp,hid,hcard,_⟩ := h.attackers c hc
      refine ⟨p,hp,hid,hcard,?_⟩
      have he := CombatPending.power_lookup_domain h.toDomain p hp
      simpa [← hid, he] using hsum
  have hass : ∀ d ∈ (g.combat.set i {c with assigned}).val,
      d.assigned.length ≤ 40 ∧ d.assigned_player.val + total d.assigned.val ≤ 23 := by
    intro d hd
    have ha := hatt d hd
    obtain ⟨p,hp,hid,hcard,hs⟩ := ha
    have hb := (CombatPending.power_facts p.card hcard).2
    have temp := h.temporary_at g.active p hp
    have physical := h.physical g.active p hp
    have counters := h.counters g.active p hp
    simp only [SpellTemporaryBounds.Stats,TwoDeck.combatPower,TwoDeck.permanent,physical,counters,Option.isSome_none,Bool.false_eq_true,ite_false,Int.natCast_zero,Int.add_zero] at temp hs
    refine ⟨?_, by omega⟩
    simp only [alloc.vec.Vec.set_val_eq] at hd
    rcases List.mem_or_eq_of_mem_set hd with hd | rfl
    · exact (h.assignments d hd).1
    · simpa [hlen] using (h.assignments c hc).1
  refine ⟨⟨?_, h.board_bound, h.active_cards, h.power_budget, h.unique, hatt, hass⟩,
    h.boards,h.graves,h.cards,h.physical,h.counters,h.temporary,h.ids,h.marked_bound,h.unique_boards,?_⟩
  · simpa [alloc.vec.Vec.length, alloc.vec.Vec.set_val_eq] using h.combat_bound
  · intro d hd
    simp only [alloc.vec.Vec.set_val_eq] at hd
    rcases List.mem_or_eq_of_mem_set hd with hd | rfl
    · exact h.references d hd
    · have he := h.references c hc
      exact ⟨hlen.trans he.1, he.2⟩

theorem total_increment (xs : List U16) (n : Nat) (v : U16) (hn : n < xs.length)
    (hv : v.val = xs[n].val + 1) : total (xs.set n v) = total xs + 1 := by
  induction xs generalizing n with
  | nil => simp at hn
  | cons x xs ih =>
    cases n with
    | zero => simp [total] at hv ⊢; omega
    | succ n =>
      have hn' : n < xs.length := by simpa using hn
      have he := ih n hn' (by simpa using hv)
      simpa [total, Nat.add_assoc] using congrArg (fun z => x.val + z) he

theorem combat_unique {decks g} (h : CombatInvariant.Inv decks g)
    (c : Combat) (hc : c ∈ g.combat.val) (d : Combat) (hd : d ∈ g.combat.val)
    (hid : c.attacker = d.attacker) : c = d := by
  have hn : (g.combat.val.map (fun x => x.attacker.val)).Nodup := by
    rcases h.valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h17,_,_,_,_⟩
    simpa [TwoDeck.abstract, TwoDeck.combat, List.map_map, Function.comp_def] using h17
  exact List.inj_on_of_nodup_map hn hc hd (congrArg UScalar.val hid)

end CombatIncrement
