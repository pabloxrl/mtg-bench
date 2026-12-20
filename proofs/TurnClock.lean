import TurnPreserve
import AdvancedClock

open Aeneas Aeneas.Std mtg_engine
namespace TurnClock
open TurnCleanup

theorem effect {g r : Game} (hp : g.phase = .Cleanup) (point : g.priority_point = none)
    (ht : 1 ≤ g.turn.val) (hc : TwoDeck.LifeClock (TwoDeck.abstract g))
    (he : Effect g r) : TwoDeck.LifeClock (TwoDeck.abstract r) := by
  by_cases hlarge : 7 < (seatAt g g.active).hand.length
  · have hr : r = g := by simpa [Effect,InteractionCleanup.Effect,hlarge] using he
    exact hr ▸ hc
  · simp only [Effect,InteractionCleanup.Effect,hlarge,↓reduceIte] at he
    obtain ⟨s0,s1,ready,turn,h0,h1,hr,hturn,frame⟩ := he
    have hl := hc.1
    have hs := hc.2
    cases ha : g.active
    all_goals
      simp only [ha,↓reduceIte,reduceCtorEq] at hr
      subst r
      refine ⟨?_,hs⟩
      intro p
      have hb := hl p
      cases p <;>
        simp [TwoDeck.abstract,TwoDeck.seat,TwoDeck.atPlayer,TwoDeck.lifeCeiling,
          TwoDeck.combatAllowance,TwoDeck.phase,TwoDeck.priorityPoint,point,Foundation.other,OpeningTransition.actorIndex,
          Array.set_val_eq,ha,hp,hturn,hr.life,h0.life,h1.life] at hb ⊢ <;> omega

end TurnClock
