import InteractionResourceResolution
import ActivatedStackTyping

open Aeneas Aeneas.Std mtg_engine
namespace InteractionResourceBoundary
open ManaGame

/-- Resolving combat damage leaves the already-empty boundary pool unchanged. -/
theorem combat_mana {g r} (h : AdvancedResolve.Effect g r) : r.mana = g.mana := by
  obtain ⟨ledger,al,dl,m0,m1,out0,out1,record,active,defender,marked0,marked1,dead0,dead1,frame⟩ := h
  rw [frame]

theorem advanced_mana {g r} (h : AdvancedAdvance.Transition g r) : r.mana = g.mana := by
  cases h with
  | pending => rfl
  | terminal resolved hn effect over => exact combat_mana (r := resolved) effect
  | normal resolved pruned hn effect live normal frame retained =>
    rw [frame]
    exact combat_mana (r := resolved) effect
  | early resolved pruned hn effect live first frame retained =>
    rw [frame]
    exact combat_mana (r := resolved) effect

/-- Cleanup retains mana; emptying occurs when the end-step priority window
closes, before cleanup and the next player's untap. -/
theorem cleanup_mana {g r} (h : TurnCleanup.Effect g r) : r.mana = g.mana := by
  unfold TurnCleanup.Effect InteractionCleanup.Effect at h
  split at h
  · rw [h]
  · obtain ⟨s0,s1,next,turn,cleared0,cleared1,readied,number,frame⟩ := h
    rw [frame]

def Empty (g : Game) : Prop := ∀ p, InteractionResources.pool g p = List.replicate 6 0

theorem empty_repeated (g : Game) (pool : interaction.ManaPool)
    (zero : InteractionMana.amounts pool = List.replicate 6 0) :
    Empty {g with mana := Array.repeat 2#usize pool} := by
  intro p
  cases p <;> simpa [InteractionResources.pool,TwoDeck.atPlayer,TwoDeck.player,Array.repeat] using zero

theorem empty_trace {g r} (counts : Counts g r) (empty : Empty r) (p : Player) :
    ManaTrace.Expanded (Projection g p) [.boundary] (Projection r p) := by
  unfold Projection boardAt
  rw [(counts p).1,(counts p).2,empty p]
  have zero : InteractionResources.total (List.replicate 6 0) 6 = 0 := by decide
  rw [zero]
  exact .boundary (.nil _)

/-- A first pass changes the priority holder without changing any resource. -/
theorem waiting (g : Game) (p : Player) :
    Projection {g with
      actor := InteractionPriority.other g.actor,
      priority := {g.priority with holder := InteractionPriority.other g.actor,passed := true}} p = Projection g p := rfl

/-- Pools and tapped sources survive a pass that resolves the top object. -/
theorem resolving {decks g r} (h : ActivatedInvariant.Domain decks g)
    (typing : ActivatedStackTyping.Valid g)
    (effect : ActivatedPassEffect.Resolved g r) (p : Player) :
    Projection r p = Projection g p := by
  have resources := InteractionResourceResolution.resolved h typing effect
  have board := resources.1 p
  unfold Projection boardAt InteractionResources.pool
  rw [board.1,board.2,resources.2]

end InteractionResourceBoundary
