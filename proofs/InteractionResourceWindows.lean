import InteractionResourceBoundary

open Aeneas Aeneas.Std mtg_engine
namespace InteractionResourceWindows
open ManaGame InteractionResourceBoundary

theorem empty_of_mana {r : Game} (pool : interaction.ManaPool)
    (zero : InteractionMana.amounts pool = List.replicate 6 0)
    (mana : r.mana = Array.repeat 2#usize pool) : Empty r := by
  intro p
  unfold InteractionResources.pool
  rw [mana]
  cases p <;> simpa [TwoDeck.atPlayer,TwoDeck.player,Array.repeat] using zero

theorem entered {g r} (h : InteractionPassEffect.Entered g r) : Counts g r ∧ Empty r := by
  obtain ⟨pool,zero,rfl⟩ := h
  exact ⟨fun _ => ⟨rfl,rfl⟩,empty_of_mana pool zero rfl⟩

theorem upkeep {g r} (h : InteractionUpkeep.Effect g r) : Counts g r ∧ Empty r := by
  obtain ⟨pool,zero,effect⟩ := h
  rcases effect with ⟨empty,rfl⟩ | ⟨lib,hand,card,library,cards,rfl⟩
  · exact ⟨fun _ => ⟨rfl,rfl⟩,empty_of_mana pool zero rfl⟩
  · refine ⟨?_,empty_of_mana pool zero rfl⟩
    intro p
    cases active : g.active <;> cases p <;>
      simp [InteractionUpkeep.drawn,InteractionUpkeep.base,InteractionDraw.activeSeat,
        TurnCleanup.seatAt,InteractionCleanup.seatAt,TwoDeck.atPlayer,TwoDeck.player,
        OpeningTransition.actorIndex,Array.set_val_eq,active]

theorem blockers {g r} (h : InteractionPassEffect.Blockers g r) : Counts g r ∧ Empty r := by
  obtain ⟨pool,initial,zero,snapshot,frame,transition⟩ := h
  have counts := advanced transition
  have mana := advanced_mana transition
  rw [frame] at counts mana
  refine ⟨counts,empty_of_mana pool zero mana⟩

theorem resumed {g r} (h : InteractionPassEffect.Resumed g r) : Counts g r ∧ Empty r := by
  obtain ⟨pool,zero,transition⟩ := h
  have counts := advanced transition
  have mana := advanced_mana transition
  exact ⟨counts,empty_of_mana pool zero mana⟩

/-- Closing an empty-stack window expires both pools. Except for cleanup's
untap, this changes no land capacity, even when it advances a damage step. -/
theorem ordinary {g r} (not_end : g.priority_point ≠ some .EndStep)
    (h : InteractionPassEffect.Boundary g r) : Counts g r ∧ Empty r := by
  unfold InteractionPassEffect.Boundary at h
  cases point : g.priority_point with
  | none =>
    simp only [point] at h
    split at h
    · obtain ⟨pool,zero,rfl⟩ := h
      exact ⟨fun _ => ⟨rfl,rfl⟩,empty_of_mana pool zero rfl⟩
    · obtain ⟨pool,zero,rfl⟩ := h
      exact ⟨fun _ => ⟨rfl,rfl⟩,empty_of_mana pool zero rfl⟩
  | some window =>
    cases window <;> simp only [point] at h
    case Upkeep => split at h; exact entered h; exact upkeep h
    case Draw => exact entered h
    case BeginningCombat =>
      obtain ⟨pool,zero,rfl⟩ := h
      exact ⟨fun _ => ⟨rfl,rfl⟩,empty_of_mana pool zero rfl⟩
    case AfterAttackers =>
      obtain ⟨pool,zero,effect⟩ := h
      rcases effect with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
        exact ⟨fun _ => ⟨rfl,rfl⟩,empty_of_mana pool zero rfl⟩
    case AfterBlockers => exact blockers h
    case AfterFirstDamage => exact resumed h
    case AfterDamage =>
      obtain ⟨pool,zero,rfl⟩ := h
      exact ⟨fun _ => ⟨rfl,rfl⟩,empty_of_mana pool zero rfl⟩
    case EndCombat =>
      obtain ⟨pool,zero,rfl⟩ := h
      exact ⟨fun _ => ⟨rfl,rfl⟩,empty_of_mana pool zero rfl⟩
    case EndStep => exact False.elim (not_end point)

def cleanupEvents (g r : Game) (p : Player) : List ManaTrace.Event :=
  if r.turn = g.turn ∨ p ≠ Foundation.other g.active then [.boundary] else [.boundary,.untap]

theorem endstep {g r} (pool : interaction.ManaPool)
    (zero : InteractionMana.amounts pool = List.replicate 6 0)
    (h : TurnCleanup.Effect {InteractionEndStep.closed g pool with phase := .Cleanup} r)
    (p : Player) : ManaTrace.Expanded (Projection g p) (cleanupEvents g r p) (Projection r p) := by
  have counts := cleaned h p
  have mana := cleanup_mana h
  have empty := empty_of_mana pool zero mana p
  change lands (boardAt r p) = lands (boardAt g p) ∧
    ready (boardAt r p) = (if r.turn = g.turn ∨ p ≠ Foundation.other g.active then
      ready (boardAt g p) else lands (boardAt g p)) at counts
  unfold Projection
  rw [counts.1,counts.2,empty]
  have total : InteractionResources.total (List.replicate 6 0) 6 = 0 := by decide
  rw [total]
  unfold cleanupEvents
  split
  · exact .boundary (.nil _)
  · exact .boundary (.untap (.nil _))

/-- Only a second pass on an empty stack expires mana. Waiting and resolution
remain separate decisions and preserve the floating pool. -/
noncomputable def passEvents (g r : Game) (p : Player) : List ManaTrace.Event := by
  classical
  exact if g.priority.passed && g.stack.val.isEmpty then
    if g.priority_point = some .EndStep then cleanupEvents g r p else [.boundary]
  else []

theorem pass_trace {decks g r} (domain : DeploymentInvariant.Inv decks g)
    (h : InteractionPassEffect.Effect g r) (p : Player) :
    ManaTrace.Expanded (Projection g p) (passEvents g r p) (Projection r p) := by
  classical
  unfold InteractionPassEffect.Effect at h
  unfold passEvents
  split at h
  · rename_i passed
    simp only [passed,Bool.true_and]
    split at h
    · rename_i empty
      simp only [empty,List.isEmpty_nil,↓reduceIte]
      split
      · rename_i end_step
        simp only [InteractionPassEffect.Boundary,end_step] at h
        obtain ⟨pool,zero,cleanup⟩ := h
        exact endstep pool zero cleanup p
      · rename_i not_end
        have resources := ordinary not_end h
        exact empty_trace resources.1 resources.2 p
    · rename_i nonempty
      have not_empty : g.stack.val.isEmpty = false := by
        cases stack : g.stack.val <;> simp_all
      simp only [not_empty,Bool.false_eq_true,↓reduceIte]
      rw [resolving domain h p]
      exact .nil _
  · rename_i not_passed
    have no : g.priority.passed = false := Bool.eq_false_iff.mpr not_passed
    simp only [no,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    rw [h,waiting]
    exact .nil _

end InteractionResourceWindows
