import TurnPreserve
import AdvancedClock

open Aeneas Aeneas.Std mtg_engine
namespace TurnClock
open TurnCleanup

theorem effect {g r : Game} (hp : g.phase = .Cleanup)
    (ht : 1 ≤ g.turn.val) (hc : TwoDeck.LifeClock (TwoDeck.abstract g))
    (he : Effect g r) : TwoDeck.LifeClock (TwoDeck.abstract r) := by
  by_cases hlarge : 7 < (seatAt g g.active).hand.length
  · have hr : r = g := by simpa [Effect,hlarge] using he
    exact hr ▸ hc
  · simp only [Effect,hlarge,↓reduceIte] at he
    obtain ⟨s0,s1,ready,library,hand,turn,h0,h1,hr,hturn,hdraw⟩ := he
    have hl := hc.1
    have hs := hc.2
    cases ha : g.active
    all_goals
      simp only [ha,↓reduceIte,reduceCtorEq] at hr
      rcases hdraw with ⟨_,_,_,rfl⟩ | ⟨c,_,_,rfl⟩
      all_goals
        refine ⟨?_,hs⟩
        intro p
        have hb := hl p
        cases p <;>
          simp [TwoDeck.abstract,TwoDeck.seat,TwoDeck.atPlayer,TwoDeck.lifeCeiling,
            TwoDeck.combatAllowance,TwoDeck.phase,Foundation.other,OpeningTransition.actorIndex,
            Array.set_val_eq,ha,hp,hturn,hr.life,h0.life,h1.life] at hb ⊢ <;> omega

end TurnClock
