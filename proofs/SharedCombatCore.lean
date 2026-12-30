import SharedCombatResolve
import SharedMarkedCore
import SharedDeathCore

open Aeneas Aeneas.Std mtg_engine
namespace SharedCombatCore

private theorem filled (ss tt : Array Seat 2#usize) (s0 s1 : Seat) :
    (ss.set 0#usize s0).set 1#usize s1 = (tt.set 0#usize s0).set 1#usize s1 := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · simp [Array.set_val_eq]
  · intro i hi hj
    have bound : i < 2 := by simpa [Array.set_val_eq] using hi
    have cases : i = 0 ∨ i = 1 := by omega
    rcases cases with rfl | rfl <;> simp [Array.set_val_eq]

theorem outcome (decks : Player → cards.Deck) (g : Game) (result : Option Outcome)
    (before : SharedDefinedCore.Core decks g) : SharedDefinedCore.Core decks {g with outcome := result} := by
  refine ⟨⟨⟨before.inventory,?_,before.events,before.board⟩,before.recipe,?_⟩,before.pending,before.payloads⟩
  · exact ⟨⟨before.resources.1.below,before.resources.1.unique⟩,before.resources.2⟩
  · exact ⟨before.temporary.nonnegative,before.temporary.power,before.temporary.toughness⟩

/-- The actual damage-step relation preserves the initialized shared core,
including death-trigger provenance after simultaneous source disappearance. -/
theorem preserves (decks : Player → cards.Deck) (g r : Game)
    (before : SharedDefinedCore.Core decks g) (effect : SharedCombatResolve.Effect g r) :
    SharedDefinedCore.Core decks r := by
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
  have marked := SharedMarkedCore.preserves decks g m0 m1 ledger.damage before zero one
  have same := filled g.seats (AdvancedResolve.hurtSeats g al dl) m0 m1
  rw [same] at marked
  have after := SharedDeathCore.preserves decks _ cleared ledger.deathtouch marked removed
  rw [state]
  split_ifs
  · exact outcome decks cleared _ after
  · exact after

@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (before : SharedDefinedCore.Core decks g) (domain : SharedCombatResolve.Domain g) :
    Game.resolve_damage_step g ⦃ r => SharedDefinedCore.Core decks r ⦄ := by
  apply WP.spec_mono (SharedCombatResolve.resolve g domain)
  exact fun r effect => preserves decks g r before effect

#print axioms outcome
#print axioms preserves
#print axioms resolves
end SharedCombatCore
