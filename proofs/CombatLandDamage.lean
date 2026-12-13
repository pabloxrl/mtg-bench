import CombatAccumulate

open Aeneas Aeneas.Std mtg_engine

namespace CombatLandDamage
open CombatSnapshot CombatAccumulate CombatLedger

def allBoard (g : Game) := (seatAt g .One).board.val ++ (seatAt g .Two).board.val

theorem all_mem (g : Game) (player : Player) (p : Permanent)
    (hp : p ∈ (seatAt g player).board.val) : p ∈ allBoard g := by
  cases player
  · exact List.mem_append_left _ hp
  · exact List.mem_append_right _ hp

theorem unique {decks g} (h : CombatInvariant.Inv decks g)
    (player other : Player) (p q : Permanent)
    (hp : p ∈ (seatAt g player).board.val) (hq : q ∈ (seatAt g other).board.val)
    (hid : p.id.val = q.id.val) : p = q := by
  have hn : ((allBoard g).map (fun p => p.id.val)).Nodup := by
    simpa [TwoDeck.boardIds,TwoDeck.abstract,TwoDeck.seat,TwoDeck.permanent,
      allBoard,seatAt,TwoDeck.player,TwoDeck.atPlayer,List.map_append,List.map_map,Function.comp_def] using h.valid.2.1
  exact List.inj_on_of_nodup_map hn (all_mem g player p hp) (all_mem g other q hq) hid

def Excluded (g : Game) (id : Nat) : Prop :=
  ∀ c ∈ g.combat.val, c.attacker.val ≠ id ∧ id ∉ c.blockers.val.map UScalar.val

theorem land_excluded {decks g} (h : CombatInvariant.Inv decks g)
    (player : Player) (p : Permanent) (hp : p ∈ (seatAt g player).board.val)
    (hl : TwoDeck.land p.card.val) : Excluded g p.id.val := by
  intro c hc
  have he := CombatState.entries h.valid (TwoDeck.combat c) (List.mem_map.mpr ⟨c,hc,rfl⟩)
  obtain ⟨⟨a,ha,hid,hnland,_,_,_⟩,_,_,hblocks,_,_⟩ := he
  have ha' : a ∈ (seatAt g g.active).board.val.map TwoDeck.permanent := ha
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha'
  constructor
  · intro heq
    have he : p = q := unique h player g.active p q hp hq (heq.symm.trans hid.symm)
    exact hnland (he ▸ hl)
  · intro hm
    obtain ⟨b,hb,hbid,hbland,_⟩ := hblocks p.id.val hm
    have hother : TwoDeck.other (TwoDeck.player g.active) = TwoDeck.player (Foundation.other g.active) := by cases g.active <;> rfl
    have hb' : b ∈ (seatAt g (Foundation.other g.active)).board.val.map TwoDeck.permanent := by
      simpa only [TwoDeck.abstract,hother,TwoDeck.seat,seatAt] using hb
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb'
    have he : p = r := unique h player (Foundation.other g.active) p r hp hr hbid.symm
    exact hbland (he ▸ hl)

theorem point_zero {g id} (h : Excluded g id) (c : Combat) (hc : c ∈ g.combat.val)
    (n : Nat) (hn : n < c.blockers.val.length) : point g c n id = 0 := by
  have he := h c hc
  have hne : c.blockers.val[n].val ≠ id := by
    intro eq
    exact he.2 (eq ▸ List.mem_map.mpr ⟨_,List.getElem_mem hn,rfl⟩)
  simp [point,getElem!_pos c.blockers.val n hn,hne,he.1]

theorem contribution_zero {g id} (h : Excluded g id) (c : Combat) (hc : c ∈ g.combat.val)
    (n : Nat) (hn : n ≤ c.blockers.val.length) : contribution g c n id = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [contribution_succ, ih (by omega), point_zero h c hc n (by omega)]

theorem hits_zero {g id} (h : Excluded g id) (n : Nat) (hn : n ≤ g.combat.val.length) :
    hits g n id = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hits_succ g n id (by omega), ih (by omega),
      contribution_zero h g.combat.val[n] (List.getElem_mem (by omega)) _ (by rfl)]

theorem Excluded.update {g id} (h : Excluded g id) (i : Usize) (c : Combat)
    (hc : c ∈ g.combat.val) (assigned : alloc.vec.Vec U16) :
    Excluded {g with combat := g.combat.set i {c with assigned}} id := by
  intro d hd
  simp only [alloc.vec.Vec.set_val_eq] at hd
  rcases List.mem_or_eq_of_mem_set hd with hd | rfl
  · exact h d hd
  · exact h c hc

end CombatLandDamage
