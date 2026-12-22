import ActivatedHealthyResolution

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedHealthy
open InteractionCombatAdvance

theorem transition (g r : Game) (h : Valid g) (step : Transition g r) : Valid r := by
  cases step with
  | pending => exact h
  | terminal resolved pending effect over => exact combat g resolved h effect
  | normal resolved pruned pending effect alive normal frame shape
  | early resolved pruned pending effect alive normal frame shape =>
    rw [frame]
    exact combat g resolved h effect

theorem drawn (g r : Game) (h : Valid g) (effect : TurnDraw.Effect g r) : Valid r := by
  rcases effect with ⟨_,rfl⟩ | ⟨library,hand,c,_,_,rfl⟩
  · exact h
  · intro i
    fin_cases i <;> cases active : g.active <;>
      simp [OpeningTransition.actorIndex,InteractionDraw.activeSeat,TwoDeck.atPlayer,TwoDeck.player,active,Array.set_val_eq]
    all_goals first | exact h 0 | exact h 1

theorem boundary (g r : Game) (h : Valid g)
    (cards : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 52)
    (effect : ActivatedBoundaryEffect.Effect g r) : Valid r := by
  cases point : g.priority_point with
  | none =>
    simp only [ActivatedBoundaryEffect.Effect,point] at effect
    split_ifs at effect <;> rw [effect] <;> exact h
  | some window =>
    cases window <;> simp only [ActivatedBoundaryEffect.Effect,point] at effect
    case Upkeep =>
      split_ifs at effect with first
      · rw [effect]; exact h
      · obtain ⟨after,draw,frame⟩ := effect
        have healthy := drawn {g with priority_point := none} after h draw
        rw [frame]
        split_ifs <;> exact healthy
    case Draw => rw [effect]; exact h
    case BeginningCombat => rw [effect]; exact h
    case AfterAttackers => split_ifs at effect <;> rw [effect] <;> exact h
    case AfterBlockers =>
      obtain ⟨started,_,frame,step⟩ := effect
      apply transition started r ?_ step
      rw [frame]
      exact h
    case AfterFirstDamage => exact transition {g with priority_point := none} r h effect
    case AfterDamage => rw [effect]; exact h
    case EndCombat => rw [effect]; exact h
    case EndStep => exact cleanup {g with phase := .Cleanup,priority_point := none} r h cards effect

#print axioms transition
#print axioms drawn
#print axioms boundary
end ActivatedHealthy
