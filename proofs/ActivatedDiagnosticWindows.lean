import ActivatedDiagnosticBounds

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedDiagnosticBounds

theorem cleanup (g r : Game) (h : Valid g) (room : g.turn.val < 83)
    (effect : InteractionCleanup.Effect g r) : Valid r := by
  unfold InteractionCleanup.Effect at effect
  split at effect
  · rw [effect]; exact ⟨h.turn,h.life⟩
  · obtain ⟨s0,s1,ready,turn,h0,h1,hr,ht,rfl⟩ := effect
    refine ⟨by change turn.val ≤ 83; omega,?_⟩
    have c0 := h.life 0
    have c1 := h.life 1
    change (TwoDeck.atPlayer g.seats .one).life.val ≤ 20 + 400 * g.turn.val at c0
    change (TwoDeck.atPlayer g.seats .two).life.val ≤ 20 + 400 * g.turn.val at c1
    have rlife := hr.life
    intro i
    fin_cases i <;> cases active : g.active
    all_goals simp [OpeningTransition.actorIndex,Foundation.other,Array.set_val_eq,active,h0.life,h1.life] at ⊢ rlife
    all_goals simp only [TwoDeck.atPlayer,Array.getElem_Nat_eq,Array.getElem_Usize_eq,Fin.val_zero,Fin.val_one] at c0 c1 rlife ⊢
    all_goals first | omega | (rw [rlife]; omega)

theorem drawn (g r : Game) (h : Valid g) (effect : TurnDraw.Effect g r) : Valid r := by
  rcases effect with ⟨_,rfl⟩ | ⟨library,hand,c,_,_,rfl⟩
  · exact ⟨h.turn,h.life⟩
  · apply frame g _ h
    · rfl
    intro i
    fin_cases i <;> cases active : g.active <;>
      simp [OpeningTransition.actorIndex,InteractionDraw.activeSeat,TwoDeck.atPlayer,TwoDeck.player,active,Array.set_val_eq]

theorem boundary (g r : Game) (h : Valid g) (room : g.turn.val < 83)
    (notBlockers : g.priority_point ≠ some .AfterBlockers)
    (notFirst : g.priority_point ≠ some .AfterFirstDamage)
    (effect : ActivatedBoundaryEffect.Effect g r) : Valid r := by
  cases point : g.priority_point with
  | none =>
    simp only [ActivatedBoundaryEffect.Effect,point] at effect
    split_ifs at effect <;> rw [effect] <;> exact ⟨h.turn,h.life⟩
  | some window =>
    cases window <;> simp only [ActivatedBoundaryEffect.Effect,point] at effect
    case Upkeep =>
      split_ifs at effect with first
      · rw [effect]; exact ⟨h.turn,h.life⟩
      · obtain ⟨after,draw,frame⟩ := effect
        have healthy := drawn {g with priority_point := none} after ⟨h.turn,h.life⟩ draw
        rw [frame]
        split_ifs <;> exact ⟨healthy.turn,healthy.life⟩
    case Draw => rw [effect]; exact ⟨h.turn,h.life⟩
    case BeginningCombat => rw [effect]; exact ⟨h.turn,h.life⟩
    case AfterAttackers => split_ifs at effect <;> rw [effect] <;> exact ⟨h.turn,h.life⟩
    case AfterBlockers => exact False.elim (notBlockers point)
    case AfterFirstDamage => exact False.elim (notFirst point)
    case AfterDamage => rw [effect]; exact ⟨h.turn,h.life⟩
    case EndCombat => rw [effect]; exact ⟨h.turn,h.life⟩
    case EndStep => exact cleanup {g with phase := .Cleanup,priority_point := none} r ⟨h.turn,h.life⟩ room effect

#print axioms cleanup
#print axioms drawn
#print axioms boundary
end ActivatedDiagnosticBounds
