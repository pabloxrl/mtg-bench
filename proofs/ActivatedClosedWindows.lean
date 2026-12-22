import ActivatedGlobalDeclarations

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedClosedWindows

def Closed (g : Game) : Prop := g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom

@[step] theorem simple (g : Game)
    (window : g.priority_point = some .Draw ∨ g.priority_point = some .BeginningCombat ∨
      g.priority_point = some .AfterDamage ∨ g.priority_point = some .EndCombat)
    (compatible : InteractionControl.Window g) :
    Game.advance_priority_window g ⦃ r => Closed r ⦄ := by
  rcases window with point | point | point | point
  · simp [Game.advance_priority_window,point,Closed]
  · simp [Game.advance_priority_window,point,Closed]
  · have phase : g.phase = .Damage := by simpa [InteractionControl.Window,point] using compatible
    simp [Game.advance_priority_window,point,Closed,Game.open_priority,InteractionPriority.new_refines,phase]
  · simp [Game.advance_priority_window,point,Closed,Game.finish_combat]

@[step] theorem main (g : Game) (phase : g.phase = .Main1 ∨ g.phase = .Main2)
    (point : g.priority_point = none) : Game.advance_priority_window g ⦃ r => Closed r ⦄ := by
  rcases phase with phase | phase
  · rw [InteractionBoundaries.main_one g point phase,WP.spec_ok]
    simp [Closed]
  · rw [InteractionBoundaries.main_two g point phase,WP.spec_ok]
    simp [Closed,phase]

@[step] theorem attackers (g : Game) (phase : g.phase = .Attack)
    (point : g.priority_point = some .AfterAttackers) :
    Game.advance_priority_window g ⦃ r => Closed r ⦄ := by
  by_cases combat : g.combat.length = 0
  · rw [InteractionBoundaries.no_attackers g point combat,WP.spec_ok]
    simp [Closed,phase]
  · rw [InteractionBoundaries.blockers g point combat,WP.spec_ok]
    simp [Closed]

@[step] theorem upkeep (g : Game) (phase : g.phase = .Main1)
    (point : g.priority_point = some .Upkeep)
    (hand : (InteractionDraw.activeSeat g).hand.length ≤ 40)
    (library : (InteractionDraw.activeSeat g).library.length ≤ 40) :
    Game.advance_priority_window g ⦃ r => Closed r ⦄ := by
  by_cases first : g.turn = 1#u16
  · simp [Game.advance_priority_window,point,first,Closed]
  · simp only [Game.advance_priority_window,point,first,↓reduceIte]
    step with TurnDraw.draws {g with priority_point := none} hand library as ⟨drawn,effect⟩
    have newPhase : drawn.phase = .Main1 := by
      rcases effect with ⟨_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ <;> rfl
    by_cases alive : drawn.outcome.isNone = true
    · simp [alive,Game.open_priority,InteractionPriority.new_refines,Closed,newPhase]
    · simp [alive,Closed,newPhase]

theorem cleanup (g r : Game) (phase : g.phase = .Cleanup)
    (effect : InteractionCleanup.Effect g r) : Closed r := by
  unfold InteractionCleanup.Effect at effect
  split at effect
  · subst r; simp [Closed,phase]
  · obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := effect
    simp [Closed]

#print axioms simple
#print axioms main
#print axioms attackers
#print axioms upkeep
#print axioms cleanup
end ActivatedClosedWindows
