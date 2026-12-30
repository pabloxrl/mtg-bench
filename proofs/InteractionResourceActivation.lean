import ManaGame

open Aeneas Aeneas.Std mtg_engine
namespace InteractionResourceActivation
open ManaGame

/-- The selected source loses exactly one unit of untapped capacity. Other
sources, the other player's board, and the stack remain unchanged. -/
theorem counts {g id r} (h : InteractionManaInvariant.Effect g id r) (player : Player) :
    lands (boardAt r player) = lands (boardAt g player) ∧
    ready (boardAt r player) + (if player = g.actor then 1 else 0) = ready (boardAt g player) := by
  obtain ⟨n,p,next,lookup,identity,available,pool,frame⟩ := h
  have index := (List.getElem?_eq_some_iff.mp lookup).1
  have flag : Mana.available p = true := by
    rcases available.1.2 with land | land | land | land <;>
      simp [Mana.available,land,available.1.1,available.2.1]
  have selected : Mana.availableAt (InteractionActivation.seat g).board.val n.val = true := by
    change Option.any Mana.available ((InteractionActivation.seat g).board.val[n.val]?) = true
    rw [lookup]
    exact flag
  have taps := ready_tapped (InteractionActivation.seat g).board.val [n.val]
    (by simp) (by intro i hi; simpa using List.mem_singleton.mp hi ▸ And.intro index selected)
  have positive : 0 < ready (InteractionActivation.seat g).board.val := by
    apply List.length_pos_iff.mpr
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_of_getElem? lookup,flag⟩)
  have capacity : ready (Deployment.tapped (InteractionActivation.seat g).board.val [n.val]) + 1 =
      ready (InteractionActivation.seat g).board.val := by
    simp only [List.length_singleton] at taps
    omega
  rw [frame]
  cases actor : g.actor <;> cases player <;>
    simpa [boardAt,TurnCleanup.seatAt,InteractionCleanup.seatAt,InteractionActivation.seat,
      TwoDeck.atPlayer,TwoDeck.player,OpeningTransition.actorIndex,Array.set_val_eq,
      Deployment.tapSeat,actor,lands_tapped] using And.intro (lands_tapped (InteractionActivation.seat g).board.val [n.val]) capacity

/-- The resource projection records the actual activation's increase in floating
mana; the independent effect retains source identity and mana color. -/
theorem trace {g id r} (h : InteractionManaInvariant.Effect g id r) (p : Player) :
    ManaTrace.Expanded (Projection g p) [] (Projection r p) := by
  have board := counts h p
  have mana := (InteractionResources.activation_pool h).2 p
  unfold Projection
  rw [board.1,mana]
  by_cases actor : p = g.actor
  · simp only [actor,↓reduceIte] at board ⊢
    rw [← board.2]
    exact .tap (.nil _)
  · simp only [actor,↓reduceIte,Nat.add_zero] at board ⊢
    rw [board.2]
    exact .nil _

end InteractionResourceActivation
