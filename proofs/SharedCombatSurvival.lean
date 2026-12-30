import SharedCombatContinuity
import SharedCombatPruning
import SharedCombatExtension
import SharedBoardTypeCombat
import SharedCombatAdvance

open Aeneas Aeneas.Std mtg_engine
namespace SharedCombatSurvival
open SharedCombatContinuity

theorem retained (g after : Game) (effect : SharedCombatResolve.Effect g after) :
    SharedCombatMembership.Retained g after := by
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
  obtain ⟨batch,s0,s1,pending,h0,h1,frame⟩ := removal
  have sub0 : (s0.board.val.map key).Sublist (g.seats[0].board.val.map key) := by
    rw [h0.2.2.2.2]
    simpa [AdvancedDeaths.survivors,Array.set_val_eq,keys0] using
      (List.filter_sublist (p := fun p => !AdvancedDeaths.dead ledger.deathtouch p) (l := m0.board.val)).map key
  have sub1 : (s1.board.val.map key).Sublist (g.seats[1].board.val.map key) := by
    rw [h1.2.2.2.2]
    simpa [AdvancedDeaths.survivors,Array.set_val_eq,keys1] using
      (List.filter_sublist (p := fun p => !AdvancedDeaths.dead ledger.deathtouch p) (l := m1.board.val)).map key
  rw [state]
  split_ifs <;> rw [frame] <;> apply SharedCombatContinuity.sublists g _
  all_goals
    intro i
    fin_cases i
    · simpa [Array.set_val_eq] using sub0
    · simpa [Array.set_val_eq] using sub1

theorem membership (g r : Game) (before : SharedCombatMembership.Valid g)
    (fresh : InteractionIdentity.Fresh g) (transition : SharedCombatAdvance.Transition g r) :
    SharedCombatMembership.Valid r := by
  cases transition with
  | pending i next => exact before
  | terminal resolved next effect over =>
    exact SharedCombatMembership.empty _ rfl
  | normal resolved pruned next effect live normal frame shape =>
    have objects := retained g resolved effect
    have active := (SharedCombatClock.effect_frames effect).2.2.2.2
    apply SharedCombatMembership.pruned g _ before fresh
    · rw [frame]
      exact objects
    · rw [frame]
      exact active
    · change pruned.combat.val.map TwoDeck.combat = _
      rw [← SharedCombatAdvance.combat_frame g resolved effect]
      rw [SharedCombatPruning.entries_frame (SharedCombatClock.nextStep resolved) (SharedCombatAdvance.opened pruned .AfterDamage)
        resolved.combat.val (by rw [frame]; rfl) (by rw [frame]; rfl)]
      exact shape
  | early resolved pruned next effect live first frame shape =>
    have objects := retained g resolved effect
    have active := (SharedCombatClock.effect_frames effect).2.2.2.2
    apply SharedCombatMembership.pruned g _ before fresh
    · rw [frame]
      exact objects
    · rw [frame]
      exact active
    · change pruned.combat.val.map TwoDeck.combat = _
      rw [← SharedCombatAdvance.combat_frame g resolved effect]
      rw [SharedCombatPruning.entries_frame (SharedCombatClock.nextStep resolved) (SharedCombatAdvance.opened pruned .AfterFirstDamage)
        resolved.combat.val (by rw [frame]; rfl) (by rw [frame]; rfl)]
      exact shape

#print axioms membership
#print axioms retained
end SharedCombatSurvival
