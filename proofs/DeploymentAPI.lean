import Deployment
import DeploymentMenus

open Aeneas Aeneas.Std mtg_engine

namespace DeploymentAPI
open Mana Deployment DeploymentMenus OpeningActions OpeningRound OpeningTransition

def seat (g : Game) : Seat := get g.seats (actorFin g.actor)

@[simp] theorem seat_at (g : Game) :
    TwoDeck.atPlayer g.seats (TwoDeck.player g.actor) = seat g := by
  cases h : g.actor <;> simp [seat, OpeningRound.get, actorFin, actorIndex, h, TwoDeck.atPlayer, TwoDeck.player]

structure Domain (g : Game) : Prop where
  phase : g.phase = .Main1 ∨ g.phase = .Main2
  outcome : g.outcome = none
  actor : g.actor = g.active
  hand_bound : (seat g).hand.length ≤ 40
  hand_cards : ∀ c ∈ (seat g).hand.val, c.val < 32
  board_bound : (seat g).board.length ≤ 40
  board_cards : ∀ p ∈ (seat g).board.val, p.card.val < 32

@[step] theorem domain_menu (g : Game) (h : Domain g) :
    Game.legal_actions g ⦃ r => r.val = menu g ⦄ := by
  apply main_menu g h.outcome h.phase
  · simpa using h.hand_bound
  · simpa using h.hand_cards
  · simpa [← h.actor] using h.board_bound
  · simpa [← h.actor] using h.board_cards

def entry (g : Game) (c : cards.Card) : Permanent :=
  { id := g.next_id, card := c, tapped := false, sick := true, damage := 0#u16 }

def Effect (g : Game) (i : Usize) (land : Bool) (ids : List Nat) (g' : Game) : Prop :=
  ∃ hand board next,
    hand.val = (seat g).hand.val.eraseIdx i.val ∧
    board.val = tapped (seat g).board.val ids ++ [entry g (seat g).hand.val[i.val]!] ∧
    next.val = g.next_id.val + 1 ∧
    g' = { g with
      seats := g.seats.set (actorIndex g.actor) { seat g with hand, board }
      next_id := next
      land_played := if land then true else g.land_played }

theorem play_land (g : Game) (h : Domain g) (i : Usize) (hid : g.next_id.val < 80)
    (hi : i.val < (seat g).hand.length)
    (hl : (seat g).hand.val[i.val]!.val = 0 ∨ (seat g).hand.val[i.val]!.val = 7 ∨ (seat g).hand.val[i.val]!.val = 19)
    (hp : g.land_played = false) :
    Game.apply g g.actor (.PlayLand i) ⦃ r => r.1 = .Ok () ∧ Effect g i true [] r.2 ⦄ := by
  unfold Game.apply
  simp only [h.outcome, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, OpeningAPI.player_ne, ne_eq, not_true_eq_false, decide_false, bind_ok]
  step with domain_menu g h
  rw [contains_refines]
  have hmem : Action.PlayLand i ∈ v.val := by
    rw [v_post, play_mem g i (by simpa using h.hand_bound)]
    simp only [seat_at]
    exact ⟨hi, ⟨(seat g).hand.val[i.val]!, by simp [hi], hl⟩, hp⟩
  simp only [alloc.vec.Vec.deref, bind_ok, Slice.from_val, hmem, decide_true, ↓reduceIte, player_index_exact]
  have hib := actor_index_bound g.actor
  have hh := h.hand_bound
  have hn := hid
  have hi_raw := hi
  dsimp only [seat, OpeningRound.get, actorFin] at hh hi_raw
  step
  step
  have hc : c.val < 32 := h.hand_cards c (by simpa [seat, OpeningRound.get, actorFin, s1_post, c_post] using (List.getElem_mem (l := s1.hand.val) (i := i.val) (by scalar_tac)))
  rw [land_refines c hc]
  have hec : c = (seat g).hand.val[i.val]! := by
    have hic : i.val < (seat g).hand.val.length := by simpa using hi
    rw [getElem!_pos (seat g).hand.val i.val hic]
    simpa only [seat, OpeningRound.get, actorFin, s1_post] using c_post
  have hland : c.val = 0 ∨ c.val = 7 ∨ c.val = 19 := by rw [hec]; exact hl
  simp only [hland, decide_true, bind_ok, ↓reduceIte]
  step
  step with CardMoves.remove_spec as ⟨removed, v1, hremoved, hv1⟩
  step
  have hs3 : s3 = { s2 with hand := v1 } := by
    simpa [index_mut_back_post, Array.set_val_eq] using s3_post
  subst s3
  step
  · have hb := h.board_bound
    dsimp only [seat, OpeningRound.get, actorFin] at hb
    scalar_tac
  step
  unfold Effect
  refine ⟨v1, v2, i1, ?_, ?_, i1_post, ?_⟩
  · simpa [seat, OpeningRound.get, actorFin, ← s2_post] using hv1
  · simpa [index_mut_back_post, Array.set_val_eq, tapped_nil, entry, hec, seat, OpeningRound.get, actorFin, s2_post] using v2_post
  · simp [seat, OpeningRound.get, actorFin, index_mut_back1_post, index_mut_back_post,
      h.outcome, s1_post, s2_post, Array.eq_iff, Array.set_val_eq]

theorem vector_capacity : 40 < Usize.max := by scalar_tac

theorem cast_creature (g : Game) (h : Domain g) (i : Usize) (hid : g.next_id.val < 80)
    (hi : i.val < (seat g).hand.length)
    (hl : ¬((seat g).hand.val[i.val]!.val = 0 ∨ (seat g).hand.val[i.val]!.val = 7 ∨ (seat g).hand.val[i.val]!.val = 19))
    (hm : Payable (seat g).board.val (seat g).hand.val[i.val]!) :
    Game.apply g g.actor (.Cast i) ⦃ r => r.1 = .Ok () ∧
      ∃ ids, paymentSpec (seat g).board.val (seat g).hand.val[i.val]! = some ids ∧
        Effect g i false ids r.2 ⦄ := by
  unfold Game.apply
  simp only [h.outcome, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, OpeningAPI.player_ne, ne_eq, not_true_eq_false, decide_false, bind_ok]
  step with domain_menu g h
  rw [contains_refines]
  have hmem : Action.Cast i ∈ v.val := by
    rw [v_post, cast_mem g i (by simpa using h.hand_bound)]
    simp only [← h.actor, seat_at]
    exact ⟨hi, (seat g).hand.val[i.val]!, by simp [hi], hl, hm⟩
  simp only [alloc.vec.Vec.deref, bind_ok, Slice.from_val, hmem, decide_true, ↓reduceIte, player_index_exact]
  have hib := actor_index_bound g.actor
  have hh := h.hand_bound
  have hn := hid
  have hb := h.board_bound
  have hi_raw := hi
  dsimp only [seat, OpeningRound.get, actorFin] at hh hi_raw hb
  step
  step
  have hec : c = (seat g).hand.val[i.val]! := by
    have hic : i.val < (seat g).hand.val.length := by simpa using hi
    rw [getElem!_pos (seat g).hand.val i.val hic]
    simpa only [seat, OpeningRound.get, actorFin, s1_post] using c_post
  have hc : c.val < 32 := h.hand_cards c (by simp [seat, OpeningRound.get, actorFin, s1_post, c_post])
  rw [land_refines c hc]
  have hland : ¬(c.val = 0 ∨ c.val = 7 ∨ c.val = 19) := by rw [hec]; exact hl
  simp only [hland, decide_false, bind_ok, Bool.false_eq_true, ↓reduceIte]
  step with payment_checked g c hc (by simpa [← h.actor] using h.board_bound)
    (by simpa [← h.actor] using h.board_cards) as ⟨pay, hpay, hpaySpec, hpaySound⟩
  have hsome : pay.isSome = true := hpay.mpr (by simpa [← h.actor, hec] using hm)
  obtain ⟨payment, hpayment⟩ : ∃ payment, pay = some payment := by
    cases pay <;> simp_all
  have hps := hpaySound payment hpayment
  have hspec : paymentSpec (seat g).board.val (seat g).hand.val[i.val]! =
      some (payment.val.map UScalar.val) := by
    simpa [hpayment, ← h.actor, hec] using hpaySpec.symm
  rw [hpayment]
  simp only [core.option.Option.unwrap, Result.ofOption, bind_ok]
  step
  have htap := tap_payment_refines s2 (alloc.vec.Vec.deref payment)
    (by have hcost := cost_bound c hc; simpa [alloc.vec.Vec.deref] using (show payment.length ≤ 6 by omega))
    (by
      intro j hj
      have hjb := (hps.2.2.1 j (by simpa [alloc.vec.Vec.deref] using hj)).1
      simpa [← h.actor, seat, OpeningRound.get, actorFin, s2_post] using hjb)
  simp only [alloc.vec.Vec.deref] at htap
  step with htap
  step
  have hs5 : s5 = tapSeat s2 (payment.val.map UScalar.val) := by
    simpa [index_mut_back_post, Array.set_val_eq, s4_post, alloc.vec.Vec.deref] using s5_post
  simp only [hs5]
  have hs2 : s2 = seat g := by simpa [seat, OpeningRound.get, actorFin] using s2_post
  have hremove := CardMoves.remove_spec (tapSeat s2 (payment.val.map UScalar.val)).hand i
    (by simpa only [tapSeat, hs2] using hi)
    (by simpa only [tapSeat, hs2] using h.hand_bound)
  step with hremove as ⟨removed, v1, hremoved, hv1⟩
  step
  have hs6 : s6 = { tapSeat s2 (payment.val.map UScalar.val) with hand := v1 } := by
    simpa [index_mut_back1_post, Array.set_val_eq, index_mut_back_post, s4_post,
      alloc.vec.Vec.deref] using s6_post
  simp only [hs6]
  have hb2 : s2.board.length ≤ 40 := by simpa only [hs2] using h.board_bound
  have hcapB : (tapSeat s2 (payment.val.map UScalar.val)).board.length < Usize.max := by
    simpa [tapSeat] using lt_of_le_of_lt hb2 vector_capacity
  step
  step
  refine ⟨payment.val.map UScalar.val, hspec, ?_⟩
  unfold Effect
  refine ⟨v1, v2, i1, ?_, ?_, i1_post, ?_⟩
  · simpa [tapSeat, seat, OpeningRound.get, actorFin, ← s2_post] using hv1
  · simpa [tapSeat, entry, seat, OpeningRound.get, actorFin, hec, s2_post] using v2_post
  · simp [tapSeat, seat, OpeningRound.get, actorFin, index_mut_back2_post,
      index_mut_back1_post, index_mut_back_post, s4_post, s2_post,
      h.outcome, alloc.vec.Vec.deref, Array.eq_iff, Array.set_val_eq]

theorem illegal_unchanged (g : Game) (h : Domain g) (a : Action) (ha : a ∉ menu g) :
    Game.apply g g.actor a ⦃ r => r.1 = .Err (.IllegalAction a g.phase) ∧ r.2 = g ⦄ := by
  unfold Game.apply
  simp only [h.outcome, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, OpeningAPI.player_ne, ne_eq, not_true_eq_false, decide_false, bind_ok]
  step with domain_menu g h
  rw [contains_refines]
  simp [alloc.vec.Vec.deref, v_post, ha]

theorem play_rejected (g : Game) (h : Domain g) (i : Usize)
    (hr : ¬(i.val < (seat g).hand.length ∧
      (∃ c, (seat g).hand.val[i.val]? = some c ∧ (c.val = 0 ∨ c.val = 7 ∨ c.val = 19)) ∧
      g.land_played = false)) :
    Game.apply g g.actor (.PlayLand i) ⦃ r => r.1 = .Err (.IllegalAction (.PlayLand i) g.phase) ∧ r.2 = g ⦄ := by
  apply illegal_unchanged g h
  simpa [play_mem g i (by simpa using h.hand_bound)] using hr

theorem cast_rejected (g : Game) (h : Domain g) (i : Usize)
    (hr : ¬(i.val < (seat g).hand.length ∧
      ∃ c, (seat g).hand.val[i.val]? = some c ∧ ¬(c.val = 0 ∨ c.val = 7 ∨ c.val = 19) ∧
        Payable (seat g).board.val c)) :
    Game.apply g g.actor (.Cast i) ⦃ r => r.1 = .Err (.IllegalAction (.Cast i) g.phase) ∧ r.2 = g ⦄ := by
  apply illegal_unchanged g h
  simpa [cast_mem g i (by simpa using h.hand_bound), ← h.actor] using hr

theorem invalid_index (g : Game) (h : Domain g) (i : Usize)
    (hi : (seat g).hand.length ≤ i.val) :
    (Game.apply g g.actor (.PlayLand i) ⦃ r => r.1 = .Err (.IllegalAction (.PlayLand i) g.phase) ∧ r.2 = g ⦄) ∧
    (Game.apply g g.actor (.Cast i) ⦃ r => r.1 = .Err (.IllegalAction (.Cast i) g.phase) ∧ r.2 = g ⦄) := by
  exact ⟨play_rejected g h i (by omega), cast_rejected g h i (by omega)⟩

theorem insufficient_mana (g : Game) (h : Domain g) (i : Usize) (c : cards.Card)
    (hc : (seat g).hand.val[i.val]? = some c)
    (hm : (scanned (matchingAt (seat g).board.val (facts c).color) (seat g).board.length).length < (facts c).colored.val ∨
      (scanned (availableAt (seat g).board.val) (seat g).board.length).length < (facts c).colored.val + (facts c).generic.val) :
    Game.apply g g.actor (.Cast i) ⦃ r => r.1 = .Err (.IllegalAction (.Cast i) g.phase) ∧ r.2 = g ⦄ := by
  apply cast_rejected g h i
  rintro ⟨_, c', hc', _, hpay⟩
  have he : c' = c := by rw [hc] at hc'; exact (Option.some.inj hc').symm
  subst c'
  unfold Payable at hpay
  simp only [alloc.vec.Vec.length] at hm
  omega

end DeploymentAPI
