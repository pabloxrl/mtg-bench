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
    (h : Killed s r dt) (hc : ∀ p ∈ s.board.val, p.card.val < 32) :
    ∀ p ∈ r.board.val, TwoDeck.land p.card.val ∨ p.damage.val < TwoDeck.toughness p.card.val := by
  intro p hp
  rw [h.board] at hp
  have hm := (AdvancedDeaths.survivor_origin dt s.board.val p).mp hp
  have ht := (toughness_facts p.card (hc p hm.1)).1
  have hd := hm.2
  simp [AdvancedDeaths.dead,ht] at hd
  unfold TwoDeck.land
  tauto

theorem nonlethal {g r : Game} (he : Effect g r) (h : AdvancedAccumulate.Domain g) :
    ∀ player, ∀ p ∈ (seatAt r player).board.val,
      TwoDeck.land p.card.val ∨ p.damage.val < TwoDeck.toughness p.card.val := by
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
    (ho : ∀ player, ∀ p ∈ (AdvancedSurvivors.board g player).val,
      AdvancedStepDomain.Land p → AdvancedNoncombat.Outside g p.id) :
    ∀ player, TwoDeck.seatValid (decks (TwoDeck.player player)) (TwoDeck.seat (seatAt r player)) := by
  have hb := AdvancedPreservation.effect_basic_domain he h.toDomain
  have hm := AdvancedStepDomain.effect_marked_bound he h ho
  have hn := nonlethal he h.toDomain
  intro player
  have hc := (cards he player).trans (hs player).1
  have ht := hc.length_eq
  simp only [TwoDeck.allCards,TwoDeck.seat,List.length_append,List.length_map,
    DeploymentState.deck_length] at ht
  refine ⟨hc,hl player,?_,?_,?_,?_,?_⟩
  · simp only [TwoDeck.seat,List.length_map]; omega
  · simp only [TwoDeck.seat,List.length_map]; omega
  · simp only [TwoDeck.seat,List.length_map]; omega
  · simp only [TwoDeck.seat,List.length_map]; omega
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact ⟨hb.cards player q hq,hm player q hq,hn player q hq⟩

end AdvancedEffectFacts
