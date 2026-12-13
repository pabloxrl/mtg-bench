import CombatPostSeat
import CombatAfterState
import CombatLandDamage

open Aeneas Aeneas.Std mtg_engine

namespace CombatPost
open CombatResolution CombatSnapshot CombatPostSeat CombatMark

def finished (g : Game) (life : U16) (out0 out1 : Seat) : Game :=
  {g with
    seats := ((hurtSeats g life).set 0#usize out0).set 1#usize out1
    actor := g.active
    phase := .Main2
    combat := alloc.vec.Vec.new Combat
    outcome := if life = 0#u16 then some {winner := g.active, reason := .Life} else g.outcome}

theorem replace_life_valid {white s} (h : TwoDeck.seatValid white (TwoDeck.seat s))
    (life : U16) (hl : life.val ≤ 20) :
    TwoDeck.seatValid white (TwoDeck.seat {s with life}) := ⟨h.1,hl,h.2.2⟩

theorem hurt_valid {decks g} (h : CombatInvariant.Inv decks g) (life : U16)
    (hl : life.val ≤ (seatAt g (Foundation.other g.active)).life.val) :
    ∀ p, TwoDeck.seatValid (decks p) (TwoDeck.seat (TwoDeck.atPlayer (hurtSeats g life) p)) := by
  have hl20 : life.val ≤ 20 := by
    have hb := (h.valid.1 (TwoDeck.player (Foundation.other g.active))).2.1
    change (seatAt g (Foundation.other g.active)).life.val ≤ 20 at hb
    omega
  intro p
  have h0 := h.valid.1 p
  have h1 := replace_life_valid h0 life hl20
  cases ha : g.active <;> cases p <;>
    simp [hurtSeats,ha,Foundation.other,OpeningTransition.actorIndex,TwoDeck.atPlayer,
      seatAt,TwoDeck.player,Array.set_val_eq,TwoDeck.abstract] at h0 h1 ⊢ <;> assumption

set_option maxHeartbeats 1000000 in
theorem assembled_valid {decks g} (h : CombatInvariant.Inv decks g)
    (hp : g.phase = .Block ∨ g.phase = .Damage) (ho : g.outcome = none)
    (life : U16) (hl : life.val ≤ (seatAt g (Foundation.other g.active)).life.val)
    (damage : Array U16 80#usize) (m0 m1 out0 out1 : Seat)
    (hm0 : Marked (TwoDeck.atPlayer (hurtSeats g life) .one) m0 damage)
    (hm1 : Marked (TwoDeck.atPlayer (hurtSeats g life) .two) m1 damage)
    (hk0 : Killed m0 out0) (hk1 : Killed m1 out1)
    (hz : ∀ player, ∀ p ∈ (seatAt g player).board.val,
      TwoDeck.land p.card.val → amount damage p.id.val = 0) :
    CombatInvariant.Inv decks (finished g life out0 out1) := by
  have hp0 := hurt_properties g life .One
  have hp1 := hurt_properties g life .Two
  simp only [TwoDeck.player] at hp0 hp1
  have hzero0 : ∀ p ∈ (TwoDeck.atPlayer (hurtSeats g life) .one).board.val,
      TwoDeck.land p.card.val → amount damage p.id.val = 0 := by
    rw [hp0.1]; exact hz .One
  have hzero1 : ∀ p ∈ (TwoDeck.atPlayer (hurtSeats g life) .two).board.val,
      TwoDeck.land p.card.val → amount damage p.id.val = 0 := by
    rw [hp1.1]; exact hz .Two
  have hv0 := seat_valid (hurt_valid h life hl .one) hm0 hk0 hzero0
  have hv1 := seat_valid (hurt_valid h life hl .two) hm1 hk1 hzero1
  have hid0 := ids_sublist hm0 hk0
  have hid1 := ids_sublist hm1 hk1
  rw [hp0.1] at hid0
  rw [hp1.1] at hid1
  have hl0 : out0.life = (TwoDeck.atPlayer (hurtSeats g life) .one).life := hk0.life.trans hm0.life
  have hl1 : out1.life = (TwoDeck.atPlayer (hurtSeats g life) .two).life := hk1.life.trans hm1.life
  let finalSeats := (TwoDeck.abstract (finished g life out0 out1)).seats
  have hfinal : ∀ p, TwoDeck.seatValid (decks p) (finalSeats p) := by
    intro p
    cases p <;> simpa [finalSeats,TwoDeck.abstract,finished,TwoDeck.atPlayer,Array.set_val_eq] using (by assumption)
  have halive : (finalSeats (TwoDeck.player g.active)).life =
      ((TwoDeck.abstract g).seats (TwoDeck.player g.active)).life := by
    cases ha : g.active <;>
      simp [finalSeats,TwoDeck.abstract,finished,TwoDeck.atPlayer,Array.set_val_eq,TwoDeck.player,
        TwoDeck.seat,hl0,hl1,hurtSeats,ha,Foundation.other,OpeningTransition.actorIndex,seatAt]
  have hdeflife : (finalSeats (TwoDeck.other (TwoDeck.player g.active))).life = life.val := by
    cases ha : g.active <;>
      simp [finalSeats,TwoDeck.abstract,finished,TwoDeck.atPlayer,Array.set_val_eq,TwoDeck.player,
        TwoDeck.seat,hl0,hl1,hurtSeats,ha,Foundation.other,OpeningTransition.actorIndex,seatAt,TwoDeck.other]
  have habstract : TwoDeck.abstract (finished g life out0 out1) =
      CombatState.finish (TwoDeck.abstract g) finalSeats := by
    have hzero : (life = 0#u16) ↔ life.val = 0 := by scalar_tac
    simp only [CombatState.finish, show (TwoDeck.abstract g).active = TwoDeck.player g.active from rfl, hdeflife]
    simp [finalSeats,TwoDeck.abstract,finished,ho,hzero,TwoDeck.loss,TwoDeck.phase]
  have hids : (TwoDeck.boardIds (CombatState.finish (TwoDeck.abstract g) finalSeats)).Sublist
      (TwoDeck.boardIds (TwoDeck.abstract g)) := by
    simpa [TwoDeck.boardIds,CombatState.finish,finalSeats,TwoDeck.abstract,finished,TwoDeck.atPlayer,
      TwoDeck.seat,TwoDeck.permanent,List.map_map,Function.comp_def,Array.set_val_eq,seatAt,TwoDeck.player] using hid0.append hid1
  refine ⟨?_,?_⟩
  · rw [habstract]
    apply CombatState.finish_valid h.valid ?_ (by simpa [TwoDeck.abstract] using ho) finalSeats hfinal hids halive
    rcases hp with hp | hp <;> simp [TwoDeck.abstract,TwoDeck.phase,hp]
  · have hn0 := board_grave_length hm0 hk0
    have hn1 := board_grave_length hm1 hk1
    rw [hp0.1,hp0.2] at hn0
    rw [hp1.1,hp1.2] at hn1
    have hb := h.budget
    simp only [DeploymentState.Budget,DeploymentState.used,TwoDeck.abstract,TwoDeck.seat,
      List.length_map,TwoDeck.atPlayer] at hb ⊢
    simp only [finished,Array.set_val_eq] at ⊢
    simp only [seatAt,TwoDeck.player,TwoDeck.atPlayer] at hn0 hn1
    simp at ⊢
    omega

end CombatPost
