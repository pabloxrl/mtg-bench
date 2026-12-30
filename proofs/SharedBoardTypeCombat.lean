import SharedCombatCore
import SharedBoardTypeFrames

open Aeneas Aeneas.Std mtg_engine
namespace SharedBoardTypeCombat
open SharedBoardTypeFrames

theorem removed (g after : Game) (dt : Array Bool 240#usize)
    (effect : TriggerDeathRemoval.Effect g after dt) (before : Valid g) : Valid after := by
  obtain ⟨batch,s0,s1,pending,h0,h1,state⟩ := effect
  rw [state]
  intro i p member
  fin_cases i
  · simp [Array.set_val_eq,h0.2.2.2.2,AdvancedDeaths.survivors] at member
    exact before 0 p member.1
  · simp [Array.set_val_eq,h1.2.2.2.2,AdvancedDeaths.survivors] at member
    exact before 1 p member.1

/-- Simultaneous marking and lethal removal retain the battlefield-type invariant,
including the terminal branch where no further decision is offered. -/
theorem preserves (g after : Game) (effect : SharedCombatResolve.Effect g after)
    (before : Valid g) : Valid after := by
  obtain ⟨ledger,al,dl,m0,m1,cleared,_,_,_,hm0,hm1,removal,state⟩ := effect
  have mapped0 := SharedCombatProjection.mapped_actual hm0 key (by intros; rfl)
  have mapped1 := SharedCombatProjection.mapped_actual hm1 key (by intros; rfl)
  have keys0 : m0.board.val.map key = g.seats[0].board.val.map key := by
    cases active : g.active <;>
      simpa [AdvancedResolve.hurtSeats,AdvancedResolve.credited,AdvancedResolve.idx,
        AdvancedResolve.seatAt,Foundation.other,TwoDeck.atPlayer,TwoDeck.player,
        Array.set_val_eq,active] using mapped0
  have keys1 : m1.board.val.map key = g.seats[1].board.val.map key := by
    cases active : g.active <;>
      simpa [AdvancedResolve.hurtSeats,AdvancedResolve.credited,AdvancedResolve.idx,
        AdvancedResolve.seatAt,Foundation.other,TwoDeck.atPlayer,TwoDeck.player,
        Array.set_val_eq,active] using mapped1
  have marked : Valid {g with seats := ((AdvancedResolve.hurtSeats g al dl).set 0#usize m0).set 1#usize m1} := by
    apply retained g _ before
    intro i
    fin_cases i <;> simp [Array.set_val_eq,keys0,keys1]
  have result := removed _ cleared ledger.deathtouch removal marked
  rw [state]
  split_ifs <;> exact result


#print axioms removed
#print axioms preserves
end SharedBoardTypeCombat
