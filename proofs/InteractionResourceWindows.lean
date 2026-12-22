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

theorem draw {g r} (h : TurnDraw.Effect g r) : Counts g r ∧ r.mana = g.mana := by
  rcases h with ⟨_,rfl⟩ | ⟨lib,hand,card,library,cards,rfl⟩
  · exact ⟨fun _ => ⟨rfl,rfl⟩,rfl⟩
  · refine ⟨?_,rfl⟩
    intro p
    cases active : g.active <;> cases p <;>
      simp [InteractionDraw.activeSeat,
        TurnCleanup.seatAt,InteractionCleanup.seatAt,TwoDeck.atPlayer,TwoDeck.player,
        OpeningTransition.actorIndex,Array.set_val_eq,active]

/-- Boundary transitions retain land availability except for next-turn untap. -/
theorem raw_ordinary {g r} (not_end : g.priority_point ≠ some .EndStep)
    (h : ActivatedBoundaryEffect.Effect g r) : Counts g r ∧ r.mana = g.mana := by
  cases point : g.priority_point with
  | none =>
    simp only [ActivatedBoundaryEffect.Effect,point] at h
    split at h <;> rw [h] <;> exact ⟨fun _ => ⟨rfl,rfl⟩,rfl⟩
  | some window =>
    cases window <;> simp only [ActivatedBoundaryEffect.Effect,point] at h
    case Upkeep =>
      split at h
      · rw [h]; exact ⟨fun _ => ⟨rfl,rfl⟩,rfl⟩
      · obtain ⟨drawn,effect,rfl⟩ := h
        have resources := draw effect
        split <;> exact resources
    case Draw | BeginningCombat | AfterDamage | EndCombat =>
      rw [h]; exact ⟨fun _ => ⟨rfl,rfl⟩,rfl⟩
    case AfterAttackers =>
      split at h <;> rw [h] <;> exact ⟨fun _ => ⟨rfl,rfl⟩,rfl⟩
    case AfterBlockers =>
      obtain ⟨initial,_,frame,transition⟩ := h
      have counts := advanced transition
      have mana := advanced_mana transition
      rw [frame] at counts mana
      exact ⟨counts,mana⟩
    case AfterFirstDamage =>
      have counts := advanced h
      have mana := advanced_mana h
      exact ⟨counts,mana⟩
    case EndStep => exact False.elim (not_end point)

theorem ordinary {g r} (not_end : g.priority_point ≠ some .EndStep)
    (h : ActivatedPassEffect.Boundary g r) : Counts g r ∧ Empty r := by
  obtain ⟨pool,zero,effect⟩ := h
  have resources := raw_ordinary (g := ActivatedWindowFrames.cleared g pool) not_end effect
  exact ⟨resources.1,empty_of_mana pool zero resources.2⟩

def cleanupEvents (g r : Game) (p : Player) : List ManaTrace.Event :=
  if r.turn = g.turn ∨ p ≠ Foundation.other g.active then [.boundary] else [.boundary,.untap]

theorem endstep {g r} (pool : interaction.ManaPool)
    (zero : InteractionMana.amounts pool = List.replicate 6 0)
    (h : TurnCleanup.Effect {ActivatedWindowFrames.cleared g pool with phase := .Cleanup,priority_point := none} r)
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

theorem pass_trace {decks g r} (domain : ActivatedInvariant.Domain decks g)
    (typing : ActivatedStackTyping.Valid g)
    (h : ActivatedPassEffect.Effect g r) (p : Player) :
    ManaTrace.Expanded (Projection g p) (passEvents g r p) (Projection r p) := by
  classical
  unfold ActivatedPassEffect.Effect at h
  unfold passEvents
  split at h
  · rename_i passed
    simp only [passed,Bool.true_and]
    split at h
    · rename_i empty
      simp only [empty,List.isEmpty_nil,↓reduceIte]
      split
      · rename_i end_step
        obtain ⟨pool,zero,cleanup⟩ := h
        simp only [ActivatedBoundaryEffect.Effect,ActivatedWindowFrames.cleared,end_step] at cleanup
        exact endstep pool zero cleanup p
      · rename_i not_end
        have resources := ordinary not_end h
        exact empty_trace resources.1 resources.2 p
    · rename_i nonempty
      have not_empty : g.stack.val.isEmpty = false := by
        cases stack : g.stack.val <;> simp_all
      simp only [not_empty,Bool.false_eq_true,↓reduceIte]
      rw [resolving domain typing h p]
      exact .nil _
  · rename_i not_passed
    have no : g.priority.passed = false := Bool.eq_false_iff.mpr not_passed
    simp only [no,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    rw [h,waiting]
    exact .nil _

end InteractionResourceWindows
