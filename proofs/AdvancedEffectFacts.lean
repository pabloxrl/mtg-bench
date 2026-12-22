import AdvancedPostSeat
import AdvancedPreservation
import AdvancedStepDomain

open Aeneas Aeneas.Std mtg_engine
set_option maxHeartbeats 1000000
namespace AdvancedEffectFacts
open AdvancedResolve AdvancedPostSeat

theorem active_life {g r : Game} (h : Effect g r) :
    (seatAt g g.active).life.val ≤ (seatAt r g.active).life.val := by
  obtain ⟨ledger,al,dl,m0,m1,o0,o1,hledger,hal,hdl,hm0,hm1,ho0,ho1,hr⟩ := h
  rw [hr]
  cases hg : g.active <;>
    simp [seatAt,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,List.getElem_set,
      idx,hurtSeats,credited,hg,Foundation.other,ho0.life,ho1.life,hm0.life,hm1.life] at hal ⊢ <;> omega

theorem cards {g r : Game} (h : Effect g r) (p : Player) :
    (TwoDeck.allCards (TwoDeck.seat (seatAt r p))).Perm
      (TwoDeck.allCards (TwoDeck.seat (seatAt g p))) := by
  obtain ⟨ledger,al,dl,m0,m1,o0,o1,hledger,hal,hdl,hm0,hm1,ho0,ho1,hr⟩ := h
  have h0 := seat_cards hm0 ho0
  have h1 := seat_cards hm1 ho1
  cases hg : g.active <;> cases p <;>
    simp [hr,seatAt,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,List.getElem_set,
      idx,hurtSeats,credited,hg,Foundation.other,TwoDeck.allCards,TwoDeck.seat] at h0 h1 ⊢ <;> assumption

theorem ids {g r : Game} (h : Effect g r) (p : Player) :
    ((seatAt r p).board.val.map (fun q => q.id.val)).Sublist
      ((seatAt g p).board.val.map (fun q => q.id.val)) := by
  obtain ⟨ledger,al,dl,m0,m1,o0,o1,hledger,hal,hdl,hm0,hm1,ho0,ho1,hr⟩ := h
  have h0 := ids_sublist hm0 ho0
  have h1 := ids_sublist hm1 ho1
  cases hg : g.active <;> cases p <;>
    simp [hr,seatAt,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,List.getElem_set,
      idx,hurtSeats,credited,hg,Foundation.other] at h0 h1 ⊢ <;> assumption

theorem outcome {g r : Game} (h : Effect g r) :
    r.outcome = if (seatAt r (Foundation.other g.active)).life.val = 0
      then some {winner := g.active, reason := .Life} else g.outcome := by
  obtain ⟨ledger,al,dl,m0,m1,o0,o1,hledger,hal,hdl,hm0,hm1,ho0,ho1,hr⟩ := h
  have hd : (dl = 0#u16) ↔ dl.val = 0 := by scalar_tac
  cases hg : g.active <;>
    simp [hr,seatAt,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,List.getElem_set,
      idx,hurtSeats,credited,hg,Foundation.other,ho0.life,ho1.life,hm0.life,hm1.life,hd]

theorem killed_nonlethal {s r : Seat} {dt : Array Bool 80#usize}
    (h : Killed s r dt) (hc : ∀ p ∈ s.board.val, p.card.val < 52) :
    ∀ p ∈ r.board.val, TwoDeck.land p.card.val ∨ (p.damage.val : Int) < TwoDeck.effectiveToughness (TwoDeck.permanent p) := by
  intro p hp
  rw [h.board] at hp
  have hm := (AdvancedDeaths.survivor_origin dt s.board.val p).mp hp
  have ht := (toughness_facts p.card (hc p hm.1)).1
  have hd := hm.2
  simp only [AdvancedDeaths.dead,ht,Bool.and_eq_false_iff,Bool.not_eq_false',
    Bool.or_eq_false_iff,decide_eq_false_iff_not,not_le] at hd
  rcases hd with land | survived
  · left; simpa [TwoDeck.land,or_assoc] using land
  · right
    change (p.damage.val : Int) < (TwoDeck.toughness p.card.val : Int) + p.temporary.toughness.val
    have less := survived.1
    omega

theorem nonlethal {g r : Game} (he : Effect g r) (h : AdvancedAccumulate.Domain g) :
    ∀ player, ∀ p ∈ (seatAt r player).board.val,
      TwoDeck.land p.card.val ∨ (p.damage.val : Int) < TwoDeck.effectiveToughness (TwoDeck.permanent p) := by
  obtain ⟨ledger,al,dl,m0,m1,o0,o1,hledger,hal,hdl,hm0,hm1,ho0,ho1,hr⟩ := he
  have hb0 := (hurt_properties g al dl .One).1
  have hb1 := (hurt_properties g al dl .Two).1
  simp only [TwoDeck.player] at hb0 hb1
  have hc0 := hm0.cards (by rw [hb0]; exact h.cards .One)
  have hc1 := hm1.cards (by rw [hb1]; exact h.cards .Two)
  have hn0 := killed_nonlethal ho0 hc0
  have hn1 := killed_nonlethal ho1 hc1
  intro player
  cases player <;>
    simp [hr,seatAt,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,List.getElem_set] at ⊢ <;> assumption

theorem seats_valid {decks : TwoDeck.Player → mtg_engine.cards.Deck} {g r : Game} (he : Effect g r) (h : AdvancedResolve.Domain g)
    (hs : ∀ p, TwoDeck.seatValid (decks (TwoDeck.player p)) (TwoDeck.seat (seatAt g p)))
    (hl : ∀ p, (seatAt r p).life.val ≤ 40000)
    (htough : ∀ player, ∀ p ∈ (AdvancedSurvivors.board g player).val,
      ((Mana.facts p.card).toughness.val : Int) + p.temporary.toughness.val ≤ 241)
    (ho : ∀ player, ∀ p ∈ (AdvancedSurvivors.board g player).val,
      AdvancedStepDomain.Land p → AdvancedNoncombat.Outside g p.id) :
    ∀ player, TwoDeck.seatValid (decks (TwoDeck.player player)) (TwoDeck.seat (seatAt r player)) := by
  have hb := AdvancedPreservation.effect_basic_domain he h.toDomain
  have hm := AdvancedStepDomain.effect_marked_bound he h htough ho
  have hn := nonlethal he h.toDomain
  intro player
  have hc := (cards he player).trans (by simpa only [List.append_nil] using (hs player).1)
  have ht := hc.length_eq
  simp only [TwoDeck.allCards,TwoDeck.seat,List.length_append,List.length_map,
    DeploymentState.deck_length] at ht
  refine ⟨by simpa only [List.append_nil] using hc,hl player,?_,?_,?_,?_,?_⟩
  · simp only [TwoDeck.seat,List.length_map]; omega
  · simp only [TwoDeck.seat,List.length_map]; omega
  · simp only [TwoDeck.seat,List.length_map]; omega
  · simp only [TwoDeck.seat,List.length_map]; omega
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact ⟨hb.cards player q hq,hm player q hq,hn player q hq⟩

def SameAttributes (before after : Permanent) : Prop :=
  before.id = after.id ∧ before.card = after.card ∧ before.tapped = after.tapped ∧ before.sick = after.sick ∧
  before.temporary.power.val = after.temporary.power.val ∧
  before.temporary.toughness.val = after.temporary.toughness.val ∧
  before.temporary.grants = after.temporary.grants

theorem seat_origin {initial mid after damage dt} (hm : Marked initial mid damage)
    (hk : Killed mid after dt) (q : Permanent) (hq : q ∈ after.board.val) :
    ∃ p ∈ initial.board.val, SameAttributes p q := by
  obtain ⟨p,hp,he,_⟩ := survivor_origin hm hk q hq
  have hi := congrArg TwoDeck.Permanent.id he
  have hc := congrArg TwoDeck.Permanent.card he
  have ht := congrArg TwoDeck.Permanent.tapped he
  have hs := congrArg TwoDeck.Permanent.sick he
  have hpw := congrArg TwoDeck.Permanent.temporaryPower he
  have hth := congrArg TwoDeck.Permanent.temporaryToughness he
  have hgr := congrArg TwoDeck.Permanent.temporaryGrants he
  simp only [TwoDeck.permanent,CombatMark.marked] at hi hc ht hs hpw hth hgr
  exact ⟨p,hp,by unfold SameAttributes; refine ⟨?_,?_,ht.symm,hs.symm,hpw.symm,hth.symm,hgr.symm⟩ <;> scalar_tac⟩

theorem origin {g r : Game} (he : Effect g r) :
    ∀ player, ∀ q ∈ (seatAt r player).board.val,
      ∃ p ∈ (seatAt g player).board.val, SameAttributes p q := by
  obtain ⟨ledger,al,dl,m0,m1,o0,o1,hledger,hal,hdl,hm0,hm1,ho0,ho1,hr⟩ := he
  have h0 := seat_origin hm0 ho0
  have h1 := seat_origin hm1 ho1
  have hb0 := (hurt_properties g al dl .One).1
  have hb1 := (hurt_properties g al dl .Two).1
  simp only [TwoDeck.player] at hb0 hb1
  rw [hb0] at h0
  rw [hb1] at h1
  intro player
  cases player <;>
    simp [hr,seatAt,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,List.getElem_set] at ⊢ <;> assumption

theorem frame {g r : Game} (he : Effect g r) :
    r = {g with seats := r.seats, outcome := r.outcome} := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hr⟩ := he
  rw [hr]

theorem budget {g r : Game} (he : Effect g r)
    (hb : DeploymentState.Budget (TwoDeck.abstract g)) :
    DeploymentState.Budget (TwoDeck.abstract r) := by
  have h0 := AdvancedPreservation.effect_capacity he .One
  have h1 := AdvancedPreservation.effect_capacity he .Two
  have hnext : r.next_id = g.next_id := by rw [frame he]
  simp only [DeploymentState.Budget,DeploymentState.used,TwoDeck.abstract,TwoDeck.seat,
    List.length_map,TwoDeck.atPlayer] at hb ⊢
  simp only [seatAt,TwoDeck.atPlayer,TwoDeck.player,alloc.vec.Vec.length] at h0 h1
  rw [hnext]
  omega

theorem SameAttributes.refl (p : Permanent) : SameAttributes p p := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem SameAttributes.trans {p q r : Permanent} (h : SameAttributes p q) (j : SameAttributes q r) :
    SameAttributes p r := by
  rcases h with ⟨hi,hc,ht,hs,hp,hh,hg⟩
  rcases j with ⟨ji,jc,jt,js,jp,jh,jg⟩
  exact ⟨hi.trans ji,hc.trans jc,ht.trans jt,hs.trans js,hp.trans jp,hh.trans jh,hg.trans jg⟩

theorem alive {g r : Game} (he : Effect g r) (hg : ∀ p, 0 < (seatAt g p).life.val)
    (hr : r.outcome = none) : ∀ p, 0 < (seatAt r p).life.val := by
  have ha := Nat.lt_of_lt_of_le (hg g.active) (AdvancedEffectFacts.active_life he)
  have hd : 0 < (seatAt r (Foundation.other g.active)).life.val := by
    apply Nat.pos_of_ne_zero
    intro hz
    have ho := AdvancedEffectFacts.outcome he
    rw [hz] at ho
    simp [hr] at ho
  intro p
  have hc : p = g.active ∨ p = Foundation.other g.active := by
    cases p <;> cases g.active <;> simp [Foundation.other]
  rcases hc with rfl | rfl
  · exact ha
  · exact hd

end AdvancedEffectFacts
