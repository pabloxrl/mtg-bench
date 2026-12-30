import SharedTurnSeats
import InteractionCleanup

open Aeneas Aeneas.Std mtg_engine
namespace SharedCleanupExecution
open InteractionCleanup OpeningTransition

/-- The actual cleanup loops accept token-bearing boards. The bound is derived
from global identity and lifetime allocation by the composition caller. -/
@[step] theorem cleanup (g : Game)
    (hb : ∀ p, (seatAt g p).board.length ≤ 240)
    (ht : g.turn.val < 65535) :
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
    step with SharedTurnSeats.clear (TwoDeck.atPlayer g.seats .one) (by simpa [seatAt,TwoDeck.player] using hb .One) as ⟨c0, hc0life, hc0hand, hc0lib, hc0grave, hc0board⟩
    rw [hback0]
    step as ⟨s1, back1, hs1, hback1⟩
    have he1 : s1 = TwoDeck.atPlayer g.seats .two := by
      simpa [TwoDeck.atPlayer, Array.set_val_eq] using hs1
    rw [he1]
    step with SharedTurnSeats.clear (TwoDeck.atPlayer g.seats .two) (by simpa [seatAt,TwoDeck.player] using hb .Two) as ⟨c1, hc1life, hc1hand, hc1lib, hc1grave, hc1board⟩
    rw [Foundation.player_other_refines]
    simp only [bind_ok]
    simp only [interaction.PriorityWindow.new, bind_ok]
    step as ⟨turn, hturn⟩
    rw [player_index_exact]
    simp only [bind_ok, hback1]
    have hnidx := actor_index_bound (Foundation.other g.active)
    step as ⟨next, backnext, hnext, hbacknext⟩
    have hn : next = if g.active = .One then c1 else c0 := by
      cases ha : g.active <;>
        simpa [ha, Foundation.other, actorIndex, Array.set_val_eq] using hnext
    have hnb : next.board.length ≤ 240 := by
      rw [hn]; split
      · have hb1 := hb .Two
        simpa [hc1board, seatAt, TwoDeck.player] using hb1
      · have hb0 := hb .One
        simpa [hc0board, seatAt, TwoDeck.player] using hb0
    step with SharedTurnSeats.untap next hnb as ⟨ready, hrlife, hrhand, hrlib, hrgrave, hrboard⟩
    simp only [Game.open_priority, interaction.PriorityWindow.new, bind_ok, hbacknext]
    change WP.spec (Result.ok _) _
    rw [WP.spec_ok]
    simp only [Effect, hlarge, ↓reduceIte]
    refine ⟨c0, c1, ready, turn, ⟨hc0life, hc0hand, hc0lib, hc0grave, hc0board⟩,
      ⟨hc1life, hc1hand, hc1lib, hc1grave, hc1board⟩, ?_, hturn, rfl⟩
    rw [← hn]
    exact ⟨hrlife, hrhand, hrlib, hrgrave, hrboard⟩


#print axioms cleanup
end SharedCleanupExecution
