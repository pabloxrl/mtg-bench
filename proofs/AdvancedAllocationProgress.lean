import AdvancedAllocationTargets
import CombatReach

open Aeneas Aeneas.Std mtg_engine
namespace AdvancedAllocationTargets
open CombatAllocation AdvancedAllocationDomain

theorem forall₂_set {xs ys : List Nat} (h : List.Forall₂ (· ≤ ·) xs ys)
    (n v : Nat) (hn : n < ys.length) (hv : v ≤ ys[n]) :
    List.Forall₂ (· ≤ ·) (xs.set n v) ys := by
  induction h generalizing n with
  | nil => simp at hn
  | cons hxy hrest ih =>
    cases n with
    | zero => exact List.Forall₂.cons hv hrest
    | succ n => exact List.Forall₂.cons hxy (ih n (by simpa using hn) (by simpa using hv))

theorem sum_map_increment {α : Type} (xs : List α) (f : α → Nat) (i : Nat) (a : α)
    (hi : i < xs.length) (ha : f a = f xs[i] + 1) :
    ((xs.set i a).map f).sum = (xs.map f).sum + 1 := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp at ha ⊢; omega
    | succ i =>
      have he := ih i (by simpa using hi) (by simpa using ha)
      simpa [Nat.add_assoc] using congrArg (fun n => f x + n) he

theorem assigned_update (g : Game) (i : Usize) (c : Combat)
    (hc : g.combat.val[i.val]? = some c) (xs : alloc.vec.Vec U16) (player : U16)
    (hv : player.val + total xs.val = c.assigned_player.val + total c.assigned.val + 1) :
    assigned (allocate g i c xs player) = assigned g + 1 := by
  obtain ⟨hi,hci⟩ := List.getElem?_eq_some_iff.mp hc
  unfold assigned
  rw [alloc.vec.Vec.set_val_eq]
  apply sum_map_increment _ _ i.val _ hi
  simpa only [hci] using hv

/-- Allocation edits preserve every part of the damage-step snapshot. -/
def snapshot (g : Game) :=
  (g.seats,g.active,g.actor,g.turn,g.phase,g.rng,g.next_id,g.land_played,
    g.priority_point,g.mana,g.stack,g.priority,g.kept,g.declarations,g.mulligans,g.bottom,g.outcome,g.first_damage_step,g.early_participants,
    g.combat.val.map (fun c => (c.attacker,c.blockers,c.blocked)))

theorem snapshot_update (g : Game) (i : Usize) (c : Combat)
    (hc : g.combat.val[i.val]? = some c) (xs : alloc.vec.Vec U16) (player : U16) :
    snapshot (allocate g i c xs player) = snapshot g := by
  obtain ⟨hi,hci⟩ := List.getElem?_eq_some_iff.mp hc
  unfold snapshot
  simp only [allocate,alloc.vec.Vec.set_val_eq,List.map_set]
  have he : (g.combat.val.map (fun c => (c.attacker,c.blockers,c.blocked)))[i.val]'(by simpa using hi) =
      (c.attacker,c.blockers,c.blocked) := by simp [hci]
  rw [← he,List.set_getElem_self]

theorem pending_exists {decks g} (h : CombatInvariant.Inv decks g) (hp : g.phase = .Damage) (point : g.priority_point = none) :
    ∃ c ∈ g.combat.val, CombatPending.Pending g c := by
  rcases h.valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h20,_⟩
  obtain ⟨c,hc,hb,a,ha,hid,hel,hs⟩ := h20 (by simp [TwoDeck.abstract,TwoDeck.phase,hp]) (by simp [TwoDeck.abstract,point])
  obtain ⟨raw,hraw,rfl⟩ := List.mem_map.mp hc
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp ha
  have hid' : p.id = raw.attacker := by change p.id.val = raw.attacker.val at hid; scalar_tac
  refine ⟨raw,hraw,?_,?_,p,hp',hid',?_⟩
  · simpa [TwoDeck.combat] using hb
  · rw [← hid',CombatPending.power_lookup h p hp']
    exact hs
  · simpa only [AdvancedParticipation.eligible_abstract] using hel

theorem next_exists {decks g} (h : CombatInvariant.Inv decks g) (hp : g.phase = .Damage) (point : g.priority_point = none) :
    ∃ (i : Usize) (c : Combat), CombatPending.Next g (some i) ∧ g.combat.val[i.val]? = some c := by
  obtain ⟨pending,hn⟩ := WP.spec_exists (CombatPending.pending_checked h)
  cases pending with
  | none =>
    obtain ⟨c,hc,hp⟩ := pending_exists h hp point
    exact False.elim (hn c hc hp)
  | some i =>
    exact ⟨i,hn.2.choose,hn,hn.2.choose_spec.1⟩

theorem blockers_nodup {decks g} (h : CombatInvariant.Inv decks g) (c : Combat) (hc : c ∈ g.combat.val) :
    c.blockers.val.Nodup := by
  have hn : ((TwoDeck.abstract g).combat.flatMap TwoDeck.Combat.blockers).Nodup := by
    rcases h.valid with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hn,_,_,_⟩; exact hn
  have he := (List.nodup_flatMap.mp hn).1 (TwoDeck.combat c) (List.mem_map.mpr ⟨c,hc,rfl⟩)
  exact List.Nodup.of_map UScalar.val he

theorem pending_domain_update {g : Game} (h : CombatPending.Domain g) (i : Usize) (c : Combat)
    (hc : c ∈ g.combat.val) (xs : alloc.vec.Vec U16) (player : U16)
    (hlen : xs.length = c.assigned.length)
    (hsum : player.val + total xs.val ≤ CombatPending.attackPower g c.attacker) :
    CombatPending.Domain (allocate g i c xs player) := by
  have hatt : ∀ d ∈ (allocate g i c xs player).combat.val,
      ∃ p ∈ CombatPending.board g, p.id = d.attacker ∧ p.card.val < 34 ∧
        d.assigned_player.val + total d.assigned.val ≤ TwoDeck.power p.card.val := by
    intro d hd
    simp only [alloc.vec.Vec.set_val_eq] at hd
    rcases List.mem_or_eq_of_mem_set hd with hd | rfl
    · exact h.attackers d hd
    · obtain ⟨p,hp,hid,hcard,_⟩ := h.attackers c hc
      refine ⟨p,hp,hid,hcard,?_⟩
      have he := CombatPending.power_lookup_domain h p hp
      simpa [← hid,he] using hsum
  have hass : ∀ d ∈ (allocate g i c xs player).combat.val,
      d.assigned.length ≤ 40 ∧ d.assigned_player.val + total d.assigned.val ≤ 5 := by
    intro d hd
    obtain ⟨p,hp,hid,hcard,hs⟩ := hatt d hd
    have hb := (CombatPending.power_facts p.card hcard).2
    refine ⟨?_,by omega⟩
    simp only [alloc.vec.Vec.set_val_eq] at hd
    rcases List.mem_or_eq_of_mem_set hd with hd | rfl
    · exact (h.assignments d hd).1
    · simpa [hlen] using (h.assignments c hc).1
  refine ⟨?_,h.board_bound,h.active_cards,h.unique,hatt,hass⟩
  simpa [alloc.vec.Vec.length,alloc.vec.Vec.set_val_eq] using h.combat_bound

end AdvancedAllocationTargets
