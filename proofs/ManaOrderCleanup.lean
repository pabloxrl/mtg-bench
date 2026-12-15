import ManaOrderTransport

open Aeneas Aeneas.Std mtg_engine
namespace ManaOrderCleanup
open ManaObservation ManaOrder

structure Seats (s t : Seat) : Prop where
  life : s.life = t.life
  hand : s.hand = t.hand
  library : s.library = t.library
  graveyard : s.graveyard = t.graveyard
  board : Covers s.board.val t.board.val

theorem seats {g h} (e : State g h) (p : Player) : Seats (TurnCleanup.seatAt g p) (TurnCleanup.seatAt h p) :=
  ⟨e.life p,e.hand p,e.library p,e.graveyard p,e.boards p⟩

theorem cleared {s t a b} (e : Seats s t) (ha : TurnCleanup.Cleared s a) (hb : TurnCleanup.Cleared t b) : Seats a b := by
  refine ⟨ha.life.trans (e.life.trans hb.life.symm),ha.hand.trans (e.hand.trans hb.hand.symm),
    ha.library.trans (e.library.trans hb.library.symm),ha.graveyard.trans (e.graveyard.trans hb.graveyard.symm),?_⟩
  rw [ha.board,hb.board]
  exact ManaOrder.clear e.board

theorem readied {s t a b} (e : Seats s t) (ha : TurnCleanup.Readied s a) (hb : TurnCleanup.Readied t b) : Seats a b := by
  refine ⟨ha.life.trans (e.life.trans hb.life.symm),ha.hand.trans (e.hand.trans hb.hand.symm),
    ha.library.trans (e.library.trans hb.library.symm),ha.graveyard.trans (e.graveyard.trans hb.graveyard.symm),?_⟩
  rw [ha.board,hb.board]
  exact of_equivalent (ManaOrder.untap e.board)

theorem updated {g h : Game} (e : State g h) {s0 s1 t0 t1 n m : Seat}
    (h0 : Seats s0 t0) (h1 : Seats s1 t1) (hn : Seats n m) (p : Player) :
    Seats
      (TwoDeck.atPlayer (((g.seats.set 0#usize s0).set 1#usize s1).set
        (OpeningTransition.actorIndex (Foundation.other g.active)) n) (TwoDeck.player p))
      (TwoDeck.atPlayer (((h.seats.set 0#usize t0).set 1#usize t1).set
        (OpeningTransition.actorIndex (Foundation.other h.active)) m) (TwoDeck.player p)) := by
  rw [← e.active]
  cases ha : g.active <;> cases p <;>
    simpa [TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,OpeningTransition.actorIndex,Foundation.other] using
      (by first | exact h0 | exact h1 | exact hn)

def output (g : Game) (s0 s1 next : Seat) (turn : U16) (outcome : Option Outcome) : Game :=
  {g with
    seats := ((g.seats.set 0#usize s0).set 1#usize s1).set
      (OpeningTransition.actorIndex (Foundation.other g.active)) next
    active := Foundation.other g.active
    actor := Foundation.other g.active
    turn
    phase := .Main1
    land_played := false
    outcome }

set_option maxHeartbeats 2000000 in
theorem outputs {g h} (e : State g h) {s0 s1 t0 t1 n m turn turn' outcome outcome'}
    (h0 : Seats s0 t0) (h1 : Seats s1 t1) (hn : Seats n m)
    (ht : turn = turn') (ho : outcome = outcome') :
    State (output g s0 s1 n turn outcome) (output h t0 t1 m turn' outcome') := by
  have hs := updated e h0 h1 hn
  constructor
  · simp only [output,e.active]
  · simp only [output,e.active]
  · exact ht
  · rfl
  · exact e.rng
  · exact e.nextId
  · rfl
  · exact e.combat
  · exact e.kept
  · exact e.declarations
  · exact e.mulligans
  · exact e.bottom
  · exact ho
  · intro p; exact (hs p).life
  · intro p; exact (hs p).hand
  · intro p; exact (hs p).library
  · intro p; exact (hs p).graveyard
  · intro p; exact (hs p).board
  · exact e.first_step
  · exact e.early

set_option maxHeartbeats 3000000 in
theorem cleanup {g h a b} (e : State g h)
    (ha : TurnCleanup.Effect g a) (hb : TurnCleanup.Effect h b) : State a b := by
  have hhand : (TurnCleanup.seatAt g g.active).hand = (TurnCleanup.seatAt h h.active).hand := by
    rw [← e.active]; exact e.hand g.active
  unfold TurnCleanup.Effect at ha hb
  rw [← hhand] at hb
  split at ha
  · rename_i hlarge
    simp only [hlarge,↓reduceIte] at hb
    subst a b
    exact e
  · rename_i hsmall
    simp only [hsmall,↓reduceIte] at hb
    obtain ⟨s0,s1,n,liba,handa,ta,h0,h1,hn,ht,ha⟩ := ha
    obtain ⟨t0,t1,m,libb,handb,tb,k0,k1,km,kt,hb⟩ := hb
    have e0 : Seats s0 t0 := cleared (seats e .One) h0 k0
    have e1 : Seats s1 t1 := cleared (seats e .Two) h1 k1
    have en : Seats n m := by
      apply readied _ hn km
      rw [← e.active]
      split <;> assumption
    have et : ta = tb := by apply UScalar.eq_of_val_eq; rw [ht,kt,e.turn]
    have finish (hla : liba = libb) (hha : handa = handb) (oa ob : Option Outcome) (heo : oa = ob) :
        State (output g s0 s1 {n with library := liba,hand := handa} ta oa)
          (output h t0 t1 {m with library := libb,hand := handb} tb ob) := by
      apply outputs e e0 e1 _ et heo
      exact ⟨en.life,hha,hla,en.graveyard,en.board⟩
    rcases ha with ⟨hena,hla,hha,rfl⟩ | ⟨ca,hla,hha,rfl⟩
    · rcases hb with ⟨henb,hlb,hhb,rfl⟩ | ⟨cb,hlb,hhb,rfl⟩
      · apply finish
        · apply alloc.vec.Vec.ext; rw [hla,hlb]
        · rw [hha,hhb,en.hand]
        · simp only [e.active]
      · have he := hena
        rw [en.library,← hlb] at he
        simp at he
    · rcases hb with ⟨henb,hlb,hhb,rfl⟩ | ⟨cb,hlb,hhb,rfl⟩
      · have he := henb
        rw [← en.library,← hla] at he
        simp at he
      · have he : liba.val ++ [ca] = libb.val ++ [cb] := by rw [hla,hlb,en.library]
        have hlists := List.append_inj' he (by simp)
        have hc : ca = cb := by simpa using hlists.2
        apply finish
        · apply alloc.vec.Vec.ext; exact hlists.1
        · apply alloc.vec.Vec.ext; rw [hha,hhb,en.hand,hc]
        · exact e.outcome

end ManaOrderCleanup
