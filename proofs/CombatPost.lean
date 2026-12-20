import CombatPostSeat
import CombatAfterState
import CombatLandDamage
import AdvancedPostGame

open Aeneas Aeneas.Std mtg_engine
namespace CombatPost

abbrev finished := AdvancedClock.finish

theorem replace_life_valid {deck s} (h : TwoDeck.seatValid deck (TwoDeck.seat s))
    (life : U16) (hl : life.val ≤ 40000) :
    TwoDeck.seatValid deck (TwoDeck.seat {s with life}) := ⟨h.1,hl,h.2.2⟩

/-- The two life credits are applied before state-based outcome selection. -/
theorem hurt_valid {decks g} (h : CombatInvariant.Inv decks g) (empty : g.stack.val = [])
    (activeLife defenderLife : U16) (ha : activeLife.val ≤ 40000) (hd : defenderLife.val ≤ 40000) :
    ∀ p, TwoDeck.seatValid (decks p)
      (TwoDeck.seat (TwoDeck.atPlayer (AdvancedResolve.hurtSeats g activeLife defenderLife) p)) := by
  have seats : ∀ p, TwoDeck.seatValid (decks p) (TwoDeck.seat (TwoDeck.atPlayer g.seats p)) := by
    intro p
    simpa [TwoDeck.abstract, empty] using h.valid.1 p
  intro p
  cases p <;> cases hp : g.active
  all_goals
    first
    | simpa [AdvancedResolve.hurtSeats,AdvancedResolve.credited,AdvancedResolve.idx,
        AdvancedResolve.seatAt,TwoDeck.atPlayer,TwoDeck.player,Foundation.other,hp,Array.set_val_eq]
        using replace_life_valid (seats .one) activeLife ha
    | simpa [AdvancedResolve.hurtSeats,AdvancedResolve.credited,AdvancedResolve.idx,
        AdvancedResolve.seatAt,TwoDeck.atPlayer,TwoDeck.player,Foundation.other,hp,Array.set_val_eq]
        using replace_life_valid (seats .one) defenderLife hd
    | simpa [AdvancedResolve.hurtSeats,AdvancedResolve.credited,AdvancedResolve.idx,
        AdvancedResolve.seatAt,TwoDeck.atPlayer,TwoDeck.player,Foundation.other,hp,Array.set_val_eq]
        using replace_life_valid (seats .two) activeLife ha
    | simpa [AdvancedResolve.hurtSeats,AdvancedResolve.credited,AdvancedResolve.idx,
        AdvancedResolve.seatAt,TwoDeck.atPlayer,TwoDeck.player,Foundation.other,hp,Array.set_val_eq]
        using replace_life_valid (seats .two) defenderLife hd

/-- Assemble the complete invariant from the actual simultaneous step effect
    and its preserved life clock, including deathtouch deaths and lifelink. -/
theorem assembled_valid {decks g r} (h : CombatInvariant.Inv decks g)
    (hp : g.phase = .Damage) (point : g.priority_point = none)
    (holder : g.priority.holder = g.active) (ho : g.outcome = none)
    (he : AdvancedResolve.Effect g r) (hl : AdvancedClock.LifeValid (finished r)) :
    CombatInvariant.Inv decks (finished r) :=
  AdvancedPostGame.finish_effect h hp point holder ho he hl

end CombatPost
