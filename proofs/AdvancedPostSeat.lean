import AdvancedConservation
import DeploymentState


open Aeneas Aeneas.Std mtg_engine

namespace AdvancedPostSeat
open AdvancedResolve AdvancedConservation CombatMark AdvancedDeaths

theorem toughness_facts (c : cards.Card) (hc : c.val < 52) :
    (Mana.facts c).toughness.val = TwoDeck.toughness c.val ∧ TwoDeck.toughness c.val ≤ 6 := by
  have hf : ∀ i : Fin 52,
      (cards.CATALOG.val[i.val]!).toughness.val = TwoDeck.toughness i.val ∧ TwoDeck.toughness i.val ≤ 6 := by
    intro i; fin_cases i <;> decide +kernel
  exact hf ⟨c.val,hc⟩

theorem survivor_origin {initial mid after damage dt}
    (hm : Marked initial mid damage) (hk : Killed mid after dt)
    (q : Permanent) (hq : q ∈ after.board.val) :
    ∃ p ∈ initial.board.val, TwoDeck.permanent q = marked damage p ∧ dead dt q = false := by
  rw [hk.board] at hq
  obtain ⟨hqm,hdead⟩ := List.mem_filter.mp hq
  have hm' : TwoDeck.permanent q ∈ initial.board.val.map (marked damage) := by
    rw [← hm.board]; exact List.mem_map.mpr ⟨q,hqm,rfl⟩
  obtain ⟨p,hp,he⟩ := List.mem_map.mp hm'
  exact ⟨p,hp,he.symm,by simpa using hdead⟩

theorem seat_cards {initial mid after damage dt}
    (hm : Marked initial mid damage) (hk : Killed mid after dt) :
    (TwoDeck.allCards (TwoDeck.seat after)).Perm (TwoDeck.allCards (TwoDeck.seat initial)) := by
  have hc := (seat_conserves hm hk).map UScalar.val
  simp only [List.map_append, List.map_map, Function.comp_def] at hc
  have hz : (after.graveyard.val.map UScalar.val ++ after.board.val.map (fun p => p.card.val)).Perm
      (initial.graveyard.val.map UScalar.val ++ initial.board.val.map (fun p => p.card.val)) :=
    List.perm_append_comm.trans (hc.trans List.perm_append_comm)
  simpa [TwoDeck.allCards,TwoDeck.seat,List.map_map,Function.comp_def,TwoDeck.permanent,
    hk.hand,hm.hand,hk.library,hm.library,List.append_assoc] using
    hz.append_left (initial.hand.val.map UScalar.val ++ initial.library.val.map UScalar.val)

theorem seat_valid {white initial mid after damage dt}
    (h : TwoDeck.seatValid white (TwoDeck.seat initial))
    (hm : Marked initial mid damage) (hk : Killed mid after dt)
    (hzero : ∀ p ∈ initial.board.val, TwoDeck.land p.card.val → amount damage p.id.val = 0)
    (htough : ∀ p ∈ initial.board.val, TwoDeck.effectiveToughness (TwoDeck.permanent p) ≤ 241) :
    TwoDeck.seatValid white (TwoDeck.seat after) := by
  have hc := (seat_cards hm hk).trans (by simpa using h.1)
  have htotal := hc.length_eq
  simp only [TwoDeck.allCards,TwoDeck.seat,List.length_append,List.length_map,
    DeploymentState.deck_length] at htotal
  refine ⟨by simpa using hc,?_,by simp only [TwoDeck.seat,List.length_map]; omega,
    by simp only [TwoDeck.seat,List.length_map]; omega,
    by simp only [TwoDeck.seat,List.length_map]; omega,
    by simp only [TwoDeck.seat,List.length_map]; omega,?_⟩
  · change after.life.val ≤ 40000
    rw [hk.life,hm.life]
    exact h.2.1
  · intro q hq
    obtain ⟨raw,hraw,rfl⟩ := List.mem_map.mp hq
    obtain ⟨p,hp,he,hdead⟩ := survivor_origin hm hk raw hraw
    have horig := h.2.2.2.2.2.2 (TwoDeck.permanent p) (List.mem_map.mpr ⟨p,hp,rfl⟩)
    have hcard : raw.card.val = p.card.val := congrArg TwoDeck.Permanent.card he
    have hdamage : raw.damage.val = p.damage.val + amount damage p.id.val := congrArg TwoDeck.Permanent.damage he
    have hcb : raw.card.val < 52 := by rw [hcard]; exact horig.1
    have hsurvive : TwoDeck.land raw.card.val ∨
        (raw.damage.val : Int) < TwoDeck.effectiveToughness (TwoDeck.permanent raw) := by
      have ht := (toughness_facts raw.card hcb).1
      simp only [dead,ht,Bool.and_eq_false_iff,Bool.not_eq_false',Bool.or_eq_false_iff,
        decide_eq_false_iff_not,not_le] at hdead
      rcases hdead with land | survived
      · left; simpa [TwoDeck.land,or_assoc] using land
      · right
        change (raw.damage.val : Int) < (TwoDeck.toughness raw.card.val : Int) + raw.temporary.toughness.val
        have less := survived.1
        omega
    refine ⟨hcb,?_,hsurvive⟩
    rcases hsurvive with hl | hd
    · change raw.damage.val ≤ 240
      have hpLand : TwoDeck.land p.card.val := hcard ▸ hl
      rw [hdamage,hzero p hp hpLand,Nat.add_zero]
      exact horig.2.1
    · have hb : TwoDeck.effectiveToughness (TwoDeck.permanent raw) ≤ 241 := by
        simpa only [he,marked,TwoDeck.effectiveToughness] using htough p hp
      change raw.damage.val ≤ 240
      omega

theorem ids_sublist {initial mid after damage dt}
    (hm : Marked initial mid damage) (hk : Killed mid after dt) :
    (after.board.val.map (fun p => p.id.val)).Sublist (initial.board.val.map (fun p => p.id.val)) := by
  have he := congrArg (List.map TwoDeck.Permanent.id) hm.board
  simp only [List.map_map,Function.comp_def,TwoDeck.permanent,marked] at he
  rw [hk.board, ← he]
  exact List.Sublist.map _ List.filter_sublist

theorem board_grave_length {initial mid after damage dt}
    (hm : Marked initial mid damage) (hk : Killed mid after dt) :
    after.board.val.length + after.graveyard.val.length =
      initial.board.val.length + initial.graveyard.val.length := by
  have he := (seat_conserves hm hk).length_eq
  simpa only [List.length_append,List.length_map] using he

end AdvancedPostSeat
