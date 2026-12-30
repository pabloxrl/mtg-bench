import SharedExactAdvance
import SharedLifeResolution

open Aeneas Aeneas.Std mtg_engine
namespace SharedFirstWindow
open SharedExactClock SharedCombatAdvance

def resumed (g : Game) : Game := {g with priority_point := none}

theorem domain (g : Game) (h : SharedCombatResolve.Domain g) : SharedCombatResolve.Domain (resumed g) :=
  ⟨⟨h.boards,h.unique,h.cards,h.powerBounds,h.powerMax,h.ids⟩,
    h.toughness,h.graves,h.life,h.marks,h.combats,h.entries,h.attackers,h.blockers,h.powers,h.assignedPower,h.pendingRoom⟩

/-- The AfterFirstDamage window retains the normal-step clock ceiling when
priority is cleared. Responses preserve its shape through SharedLifeResolution. -/
theorem clock (g : Game) (point : g.priority_point = some .AfterFirstDamage)
    (bounded : WindowValid g) : WindowValid (resumed g) := by
  intro p
  simpa only [windowCeiling,point,resumed,ceiling,AdvancedResolve.seatAt] using bounded p

theorem normal (g r : Game) (first : g.first_damage_step = false)
    (transition : Transition (resumed g) r) : r.first_damage_step = false := by
  cases transition with
  | pending i next => exact first
  | terminal resolved next effect over => rfl
  | normal resolved pruned next effect live normal frame retained =>
    rw [frame]; rfl
  | early resolved pruned next effect live early frame retained =>
    have same := (SharedExactClock.effect_frames effect).2.2.1
    have original : (resumed g).first_damage_step = false := first
    rw [original] at same
    rw [same] at early
    contradiction

/-- This reduces the genuine extracted AfterFirstDamage branch, rather than
assuming that a model's resume operation is the production transition. -/
@[step] theorem advances (decks : Player → cards.Deck) (g : Game)
    (core : SharedDefinedCore.Core decks g) (exactBudget : SharedExactAllocation.Budget decks g)
    (ready : SharedCombatResolve.Domain g) (bounded : WindowValid g)
    (point : g.priority_point = some .AfterFirstDamage) (phase : g.phase = .Damage)
    (first : g.first_damage_step = false) :
    Game.advance_priority_window g ⦃ r =>
      Transition (resumed g) r ∧ SharedDefinedCore.Core decks r ∧
      SharedExactAllocation.Budget decks r ∧ WindowValid r ∧ r.first_damage_step = false ⦄ := by
  simp only [Game.advance_priority_window,point]
  change Game.advance_damage (resumed g) ⦃ r => _ ⦄
  have preserved := SharedControlFrame.preserves decks g (resumed g) core rfl rfl rfl rfl
  apply WP.spec_mono (SharedExactAdvance.advance decks (resumed g) preserved exactBudget (domain g ready)
    (clock g point bounded) rfl phase (by intro impossible; simp [resumed,first] at impossible))
  exact fun r h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,normal g r first h.1⟩

#print axioms clock
#print axioms advances
end SharedFirstWindow
