import SharedCombatResolve
import SharedCombatProjection
import SharedExactAllocation

open Aeneas Aeneas.Std mtg_engine
namespace SharedExactCombat

private theorem filled (ss tt : Array Seat 2#usize) (s0 s1 : Seat) :
    (ss.set 0#usize s0).set 1#usize s1 = (tt.set 0#usize s0).set 1#usize s1 := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · simp [Array.set_val_eq]
  · intro i hi hj
    have bound : i < 2 := by simpa [Array.set_val_eq] using hi
    have cases : i = 0 ∨ i = 1 := by omega
    rcases cases with rfl | rfl <;> simp [Array.set_val_eq]

open SharedExactAllocation

set_option maxHeartbeats 600000 in
theorem marked (decks : Player → cards.Deck) (g : Game) (s0 s1 : Seat)
    (damage : Array U16 240#usize) (before : Budget decks g)
    (zero : AdvancedResolve.Marked {g.seats[0] with life := s0.life} s0 damage)
    (one : AdvancedResolve.Marked {g.seats[1] with life := s1.life} s1 damage) :
    Budget decks {g with seats := (g.seats.set 0#usize s0).set 1#usize s1} := by
  have t0 := SharedCombatProjection.token_credit zero
  have t1 := SharedCombatProjection.token_credit one
  have c0 := SharedCombatProjection.counter_credit zero
  have c1 := SharedCombatProjection.counter_credit one
  change TokenCapacity.seat s0 = TokenCapacity.seat g.seats[0] at t0
  change TokenCapacity.seat s1 = TokenCapacity.seat g.seats[1] at t1
  change CounterCapacity.seat s0 = CounterCapacity.seat g.seats[0] at c0
  change CounterCapacity.seat s1 = CounterCapacity.seat g.seats[1] at c1
  have u0 := SharedCombatProjection.counters zero
  have u1 := SharedCombatProjection.counters one
  simpa [Budget,TokenCapacity.remaining,CounterCapacity.remaining,CounterCapacity.used,
    Array.set_val_eq,t0,t1,c0,c1,u0,u1] using before

/-- The actual damage-step relation preserves the initialized shared core,
including death-trigger provenance after simultaneous source disappearance. -/
theorem preserves (decks : Player → cards.Deck) (g r : Game)
    (before : Budget decks g) (effect : SharedCombatResolve.Effect g r) :
    Budget decks r := by
  obtain ⟨ledger,al,dl,m0,m1,cleared,_,_,_,hm0,hm1,removed,state⟩ := effect
  have zero : AdvancedResolve.Marked {g.seats[0] with life := m0.life} m0 ledger.damage := by
    refine ⟨rfl,?_,?_,?_,?_⟩
    all_goals cases active : g.active
    all_goals first
      | simpa [AdvancedResolve.hurtSeats,AdvancedResolve.credited,AdvancedResolve.idx,
          AdvancedResolve.seatAt,Foundation.other,TwoDeck.atPlayer,TwoDeck.player,
          Array.set_val_eq,active] using hm0.hand
      | simpa [AdvancedResolve.hurtSeats,AdvancedResolve.credited,AdvancedResolve.idx,
          AdvancedResolve.seatAt,Foundation.other,TwoDeck.atPlayer,TwoDeck.player,
          Array.set_val_eq,active] using hm0.library
      | simpa [AdvancedResolve.hurtSeats,AdvancedResolve.credited,AdvancedResolve.idx,
          AdvancedResolve.seatAt,Foundation.other,TwoDeck.atPlayer,TwoDeck.player,
          Array.set_val_eq,active] using hm0.graveyard
      | simpa [AdvancedResolve.hurtSeats,AdvancedResolve.credited,AdvancedResolve.idx,
          AdvancedResolve.seatAt,Foundation.other,TwoDeck.atPlayer,TwoDeck.player,
          Array.set_val_eq,active] using hm0.board
  have one : AdvancedResolve.Marked {g.seats[1] with life := m1.life} m1 ledger.damage := by
    refine ⟨rfl,?_,?_,?_,?_⟩
    all_goals cases active : g.active
    all_goals first
      | simpa [AdvancedResolve.hurtSeats,AdvancedResolve.credited,AdvancedResolve.idx,
          AdvancedResolve.seatAt,Foundation.other,TwoDeck.atPlayer,TwoDeck.player,
          Array.set_val_eq,active] using hm1.hand
      | simpa [AdvancedResolve.hurtSeats,AdvancedResolve.credited,AdvancedResolve.idx,
          AdvancedResolve.seatAt,Foundation.other,TwoDeck.atPlayer,TwoDeck.player,
          Array.set_val_eq,active] using hm1.library
      | simpa [AdvancedResolve.hurtSeats,AdvancedResolve.credited,AdvancedResolve.idx,
          AdvancedResolve.seatAt,Foundation.other,TwoDeck.atPlayer,TwoDeck.player,
          Array.set_val_eq,active] using hm1.graveyard
      | simpa [AdvancedResolve.hurtSeats,AdvancedResolve.credited,AdvancedResolve.idx,
          AdvancedResolve.seatAt,Foundation.other,TwoDeck.atPlayer,TwoDeck.player,
          Array.set_val_eq,active] using hm1.board
  have marked := marked decks g m0 m1 ledger.damage before zero one
  have same := filled g.seats (AdvancedResolve.hurtSeats g al dl) m0 m1
  rw [same] at marked
  have after := SharedExactAllocation.removal decks _ cleared ledger.deathtouch removed marked
  rw [state]
  split_ifs
  · exact after
  · exact after

@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (before : Budget decks g) (domain : SharedCombatResolve.Domain g) :
    Game.resolve_damage_step g ⦃ r => Budget decks r ⦄ := by
  apply WP.spec_mono (SharedCombatResolve.resolve g domain)
  exact fun r effect => preserves decks g r before effect

#print axioms marked
#print axioms preserves
#print axioms resolves
end SharedExactCombat
