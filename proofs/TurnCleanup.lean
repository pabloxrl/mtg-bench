import TurnMenus

open Aeneas Aeneas.Std mtg_engine
namespace TurnCleanup
open OpeningTransition

def seatAt (g : Game) (p : Player) := TwoDeck.atPlayer g.seats (TwoDeck.player p)

structure Cleared (s r : Seat) : Prop where
  life : r.life = s.life
  hand : r.hand = s.hand
  library : r.library = s.library
  graveyard : r.graveyard = s.graveyard
  board : r.board.val = s.board.val.map TurnSeats.cleared

structure Readied (s r : Seat) : Prop where
  life : r.life = s.life
  hand : r.hand = s.hand
  library : r.library = s.library
  graveyard : r.graveyard = s.graveyard
  board : r.board.val = s.board.val.map TurnSeats.ready

/-- The cleanup boundary clears both boards before the next player's untap/draw.
    The hand-size guard leaves every field unchanged while discards remain. -/
def Effect (g r : Game) : Prop :=
  if 7 < (seatAt g g.active).hand.length then r = g else
  ∃ (s0 s1 ready : Seat) (library hand : alloc.vec.Vec cards.Card) (turn : U16),
    Cleared (TwoDeck.atPlayer g.seats .one) s0 ∧
    Cleared (TwoDeck.atPlayer g.seats .two) s1 ∧
    Readied (if g.active = .One then s1 else s0) ready ∧
    turn.val = g.turn.val + 1 ∧
    ((ready.library.val = [] ∧ library.val = [] ∧ hand = ready.hand ∧
      r = {g with
        seats := ((g.seats.set 0#usize s0).set 1#usize s1).set
          (actorIndex (Foundation.other g.active)) {ready with library, hand},
        active := Foundation.other g.active, actor := Foundation.other g.active,
        turn, phase := .Main1, land_played := false,
        outcome := some {winner := g.active, reason := .EmptyLibrary}}) ∨
    (∃ c, library.val ++ [c] = ready.library.val ∧ hand.val = ready.hand.val ++ [c] ∧
      r = {g with
        seats := ((g.seats.set 0#usize s0).set 1#usize s1).set
          (actorIndex (Foundation.other g.active)) {ready with library, hand},
        active := Foundation.other g.active, actor := Foundation.other g.active,
        turn, phase := .Main1, land_played := false}))

@[simp] theorem other_other (p : Player) : Foundation.other (Foundation.other p) = p := by
  cases p <;> rfl

theorem pop_empty (v : alloc.vec.Vec cards.Card) (h : v.val = []) :
    pop_card v = .ok (none, v) := by
  simp [pop_card, alloc.vec.Vec.is_empty, h]

@[step] theorem cleanup (g : Game)
    (hb : ∀ p, (seatAt g p).board.length ≤ 40)
    (hh : ∀ p, (seatAt g p).hand.length ≤ 40)
    (hl : ∀ p, (seatAt g p).library.length ≤ 40)
    (ht : g.turn.val < 83) :
    Game.cleanup g ⦃ r => Effect g r ⦄ := by
  unfold Game.cleanup
  rw [player_index_exact]
  simp only [bind_ok]
  have hidx := actor_index_bound g.active
  step as ⟨s, hs⟩
  have he : s = seatAt g g.active := by
    cases ha : g.active <;> simpa [seatAt, TwoDeck.atPlayer, TwoDeck.player, ha, actorIndex] using hs
  rw [he]
  by_cases hlarge : 7 < (seatAt g g.active).hand.length
  · have hc : alloc.vec.Vec.len (seatAt g g.active).hand > 7#usize := by scalar_tac
    simp [hc, Effect, hlarge]
  · have hc : ¬alloc.vec.Vec.len (seatAt g g.active).hand > 7#usize := by scalar_tac
    simp only [hc, ↓reduceIte]
    step as ⟨s0, back0, hs0, hback0⟩
    have he0 : s0 = TwoDeck.atPlayer g.seats .one := by simpa [TwoDeck.atPlayer] using hs0
    rw [he0]
    step with TurnSeats.clear (TwoDeck.atPlayer g.seats .one) (by simpa [seatAt,TwoDeck.player] using hb .One) as ⟨c0, hc0life, hc0hand, hc0lib, hc0grave, hc0board⟩
    rw [hback0]
    step as ⟨s1, back1, hs1, hback1⟩
    have he1 : s1 = TwoDeck.atPlayer g.seats .two := by
      simpa [TwoDeck.atPlayer, Array.set_val_eq] using hs1
    rw [he1]
    step with TurnSeats.clear (TwoDeck.atPlayer g.seats .two) (by simpa [seatAt,TwoDeck.player] using hb .Two) as ⟨c1, hc1life, hc1hand, hc1lib, hc1grave, hc1board⟩
    rw [Foundation.player_other_refines]
    simp only [bind_ok]
    step as ⟨turn, hturn⟩
    rw [player_index_exact]
    simp only [bind_ok, hback1]
    have hnidx := actor_index_bound (Foundation.other g.active)
    step as ⟨next, backnext, hnext, hbacknext⟩
    have hn : next = if g.active = .One then c1 else c0 := by
      cases ha : g.active <;>
        simpa [ha, Foundation.other, actorIndex, Array.set_val_eq] using hnext
    have hnb : next.board.length ≤ 40 := by
      rw [hn]; split
      · have hb1 := hb .Two
        simpa [hc1board, seatAt, TwoDeck.player] using hb1
      · have hb0 := hb .One
        simpa [hc0board, seatAt, TwoDeck.player] using hb0
    step with TurnSeats.untap next hnb as ⟨ready, hrlife, hrhand, hrlib, hrgrave, hrboard⟩
    have hrl : ready.library.length ≤ 40 := by
      rw [hrlib, hn]; split
      · simpa [hc1lib, seatAt, TwoDeck.player] using hl .Two
      · simpa [hc0lib, seatAt, TwoDeck.player] using hl .One
    have hrh : ready.hand.length ≤ 40 := by
      rw [hrhand, hn]; split
      · simpa [hc1hand, seatAt, TwoDeck.player] using hh .Two
      · simpa [hc0hand, seatAt, TwoDeck.player] using hh .One
    have cr0 : Cleared (TwoDeck.atPlayer g.seats .one) c0 := ⟨hc0life,hc0hand,hc0lib,hc0grave,hc0board⟩
    have cr1 : Cleared (TwoDeck.atPlayer g.seats .two) c1 := ⟨hc1life,hc1hand,hc1lib,hc1grave,hc1board⟩
    have rr : Readied (if g.active = .One then c1 else c0) ready := by
      rw [← hn]; exact ⟨hrlife,hrhand,hrlib,hrgrave,hrboard⟩
    by_cases hempty : ready.library.val = []
    · rw [pop_empty _ hempty]
      simp only [bind_ok, Foundation.player_other_refines, other_other, hbacknext, WP.spec_ok]
      apply (WP.spec_ok _).mpr
      simp only [Effect, hlarge, ↓reduceIte]
      exact ⟨c0,c1,ready,ready.library,ready.hand,turn,cr0,cr1,rr,hturn,
        Or.inl ⟨hempty,hempty,rfl,rfl⟩⟩
    · have hpos : 0 < ready.library.length := by
        change 0 < ready.library.val.length
        exact List.length_pos_iff.mpr hempty
      step with Opening.pop_spec ready.library hpos hrl as ⟨o,lib,c,ho,hlib⟩
      simp only [ho]
      step as ⟨hand,hhand⟩
      simp only [hbacknext, WP.spec_ok]
      simp only [Effect, hlarge, ↓reduceIte]
      exact ⟨c0,c1,ready,lib,hand,turn,cr0,cr1,rr,hturn,Or.inr ⟨c,hlib,hhand,rfl⟩⟩

end TurnCleanup
