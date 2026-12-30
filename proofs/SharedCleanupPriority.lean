import SharedCleanupCore
import SharedCleanupClock
import SharedPriorityWindows
import ActivatedEndStep

open Aeneas Aeneas.Std mtg_engine
namespace SharedCleanupPriority

/-- The cleanup contract includes independently initialized battlefield types
and the mandatory-draw bound. Global induction must preserve both at callers. -/
theorem preserves (decks : Player → cards.Deck) (g r : Game)
    (before : SharedPriorityCore.Core decks g) (typed : SharedBoardTypeFrames.Valid g)
    (clock : ActivatedDrawClock.Bounded g) (live : g.outcome = none)
    (phase : g.phase = .Cleanup) (point : g.priority_point = none) (positive : 1 ≤ g.turn.val)
    (empty : g.stack.val = []) (batch : g.triggers.pending.val = [])
    (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0)
    (effect : InteractionCleanup.Effect g r) :
    SharedPriorityCore.Core decks r ∧ SharedBoardTypeFrames.Valid r ∧
      ActivatedDrawClock.Bounded r ∧ r.triggers.pending.val = [] := by
  have core := SharedCleanupCore.preserves decks g r before.toExact typed effect
  have life := SharedCleanupClock.clock g r before.clock phase point positive effect
  have draw := ActivatedEndStep.cleanup_clock g r clock live (by simp [point]) effect
  obtain ⟨stack,triggers,nextId,zones⟩ := SharedCleanupFrames.zones g r effect
  have pools := (ActivatedCleanup.frames g r effect).2.1
  have pending : r.triggers.pending.val = [] := by rw [triggers]; exact batch
  have spending : SharedPotential.Budget r := SharedPotential.reset decks r core.1.inventory core.1.resources.1
    (by rw [stack]; exact empty) (by intro i; rw [pools]; exact mana i)
  have protocol : SharedProtocol.Valid r := by
    unfold InteractionCleanup.Effect at effect
    split at effect
    · rw [effect]; exact before.protocol
    · obtain ⟨s0,s1,ready,turn,h0,h1,hr,ht,state⟩ := effect
      exact SharedPriorityWindows.no_pending r pending (by rw [state]) (by rw [state])
  exact ⟨⟨⟨core.1,spending⟩,protocol,life⟩,core.2,draw,pending⟩

@[step] theorem cleanup (decks : Player → cards.Deck) (g : Game)
    (before : SharedPriorityCore.Core decks g) (typed : SharedBoardTypeFrames.Valid g)
    (clock : ActivatedDrawClock.Bounded g) (live : g.outcome = none)
    (phase : g.phase = .Cleanup) (point : g.priority_point = none) (positive : 1 ≤ g.turn.val)
    (empty : g.stack.val = []) (batch : g.triggers.pending.val = [])
    (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0) :
    Game.cleanup g ⦃ r => SharedPriorityCore.Core decks r ∧ SharedBoardTypeFrames.Valid r ∧
      ActivatedDrawClock.Bounded r ∧ r.triggers.pending.val = [] ⦄ := by
  have bounds := SharedRecipeReadiness.deaths decks g before.toRecipe
  have boards : ∀ p, (InteractionCleanup.seatAt g p).board.length ≤ 240 := by
    intro p
    cases p
    · exact bounds.boards 0
    · exact bounds.boards 1
  have turn := ActivatedDrawClock.turn_bound g clock live
  apply WP.spec_mono (SharedCleanupExecution.cleanup g boards (by omega))
  exact fun r effect => preserves decks g r before typed clock live phase point positive empty batch mana effect

#print axioms preserves
#print axioms cleanup
end SharedCleanupPriority
