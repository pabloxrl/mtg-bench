import InterfaceClone
import OpeningRound

open Aeneas Aeneas.Std mtg_engine

namespace Representation

/-- The two extracted redraw branches share exactly the same computation.
These are kernel-checked equalities of actual generated definitions, not edits
to the extraction or manually substituted implementations. -/
theorem redraw_copy_body : Game.apply_loop1_loop0.body = Game.apply_loop0_loop0.body := rfl

theorem redraw_copy : Game.apply_loop1_loop0 = Game.apply_loop0_loop0 := rfl

theorem redraw_round_body : Game.apply_loop1.body = Game.apply_loop0.body := rfl

theorem player_clone (p : Player) : Player.Insts.CoreCloneClone.clone p = .ok p := rfl

theorem phase_clone (p : Phase) : Phase.Insts.CoreCloneClone.clone p = .ok p := rfl

theorem declaration_clone (d : MulliganDeclaration) :
    MulliganDeclaration.Insts.CoreCloneClone.clone d = .ok d := rfl

theorem declaration_eq (a b : MulliganDeclaration) :
    ∃ r, MulliganDeclaration.Insts.CoreCmpPartialEqMulliganDeclaration.eq a b = .ok r ∧
      (r = true ↔ a = b) := by
  cases a <;> cases b <;>
    simp [MulliganDeclaration.Insts.CoreCmpPartialEqMulliganDeclaration.eq,
      MulliganDeclaration.read_discriminant]

/-- Duplicate extracted menu bodies inherit the canonical loop refinement. -/
theorem menu_body_3 : Game.decision_actions_loop3.body = Game.decision_actions_loop2.body := rfl
theorem menu_body_7 : Game.decision_actions_loop7.body = Game.decision_actions_loop1.body := rfl
theorem menu_body_8 : Game.decision_actions_loop8.body = Game.decision_actions_loop2.body := rfl
theorem menu_body_9 : Game.decision_actions_loop9.body = Game.decision_actions_loop2.body := rfl

end Representation
