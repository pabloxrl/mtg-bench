import SharedDeclarationFrame
import SharedCastSelection
import SharedSpendingCore
import SharedExactStateCasting
import SharedPotentialCasting
import SharedProtocolFrame

open Aeneas Aeneas.Std mtg_engine
namespace SharedSpendingCasting
open InteractionActivation

/-- Actual menu membership supplies index and successful payment; initialized
resource invariants supply stack capacity. The action preserves both resource
and trigger-aware control invariants without caller-supplied payment equations. -/
@[step] theorem paid (decks : Player → cards.Deck) (g : Game) (hand : Usize)
    (payment : interaction.ManaPool) (actions : alloc.vec.Vec Action)
    (before : SharedSpendingCore.Core decks g) (protocol : SharedProtocol.Valid g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.CastPaid hand payment ∈ actions.val) :
    Game.apply g g.actor (.CastPaid hand payment) ⦃ r =>
      r.1 = .Ok () ∧ SharedSpendingCore.Core decks r.2 ∧ SharedProtocol.Valid r.2 ∧ SharedDeclarationFrame.Frame g r.2 ⦄ := by
  have offered := SharedCastSelection.legal_spell decks g before.toCore live priority actions menu
    (.CastPaid hand payment) trivial legal
  have selected := InteractionCastSelection.paid _ _ _ _ _ hand payment offered
  have inside := selected.1
  have handBound : (seat g).hand.length ≤ 40 := by
    have count := SharedInventory.total decks g before.inventory g.actor
    simp only [SharedInventory.inventory,SpellDestroy.seatInventory,List.length_append,
      InteractionInventory.actor_seat] at count
    change (seat g).hand.val.length ≤ 40
    omega
  have registered : ((seat g).hand.val[hand.val]'inside).val < 60 := by
    apply SharedInventory.supported decks g before.inventory g.actor
    have member := List.getElem_mem (l := (seat g).hand.val) inside
    simp [SharedInventory.inventory,SpellDestroy.seatInventory,InteractionInventory.actor_seat,member]
  obtain ⟨next,paid⟩ := InteractionCastSelection.payment (pool g) payment _ selected.2.2.1
  have paidActual : interaction.ManaPool.pay (pool g)
      (Mana.facts ((seat g).hand.val[hand.val]'inside)).cost payment = .ok (some next) := by
    simpa only [_root_.getElem!_pos (seat g).hand.val hand.val inside] using paid
  have empty := TriggerMenu.ordinary_empty g actions (.CastPaid hand payment) live menu legal
    (by simp [TriggerMenu.PlacementChoice])
  have noTriggers := SharedProtocol.empty g.triggers empty
  have holder := protocol.ordinary noTriggers priority
  have capacity := (SharedPotential.capacity g before.spending before.events before.resources.2.1).2
  apply WP.spec_mono (WP.spec_and (WP.spec_and
    (SharedExactStateCasting.paid decks g hand payment next actions before.toExact
      live holder menu legal handBound inside registered capacity paidActual)
    (SharedPotentialCasting.paid g hand payment next actions before.spending
      live holder menu legal handBound inside registered capacity paidActual))
    (InteractionCasting.creature_cast_with_room g hand payment next actions
      live holder menu legal handBound inside registered capacity paidActual))
  rintro r ⟨⟨exactState,budget⟩,_,remaining,stack,removed,pushed,state⟩
  refine ⟨exactState.1,⟨exactState.2,budget.2⟩,?_,?_⟩
  · rw [state]
    exact SharedProtocolFrame.acted g _ protocol noTriggers rfl rfl rfl rfl rfl rfl
  · rw [state]
    refine ⟨⟨rfl,?_⟩,?_,?_⟩
    · intro i
      fin_cases i <;> cases actor : g.actor <;>
        simp [InteractionActivation.seat,OpeningTransition.actorIndex,Array.set_val_eq,actor]
    · intro i
      fin_cases i <;> cases actor : g.actor <;>
        simp [InteractionActivation.seat,OpeningTransition.actorIndex,Array.set_val_eq,actor]
    · intro types
      apply SharedBoardTypeFrames.boards_eq g _ types
      intro i
      fin_cases i <;> cases actor : g.actor <;>
        simp [InteractionActivation.seat,OpeningTransition.actorIndex,Array.set_val_eq,actor]

@[step] theorem targeted (decks : Player → cards.Deck) (g : Game) (hand : Usize)
    (payment : interaction.ManaPool) (targets : Targets) (actions : alloc.vec.Vec Action)
    (before : SharedSpendingCore.Core decks g) (protocol : SharedProtocol.Valid g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.CastTargeted hand payment targets ∈ actions.val) :
    Game.apply g g.actor (.CastTargeted hand payment targets) ⦃ r =>
      r.1 = .Ok () ∧ SharedSpendingCore.Core decks r.2 ∧ SharedProtocol.Valid r.2 ∧ SharedDeclarationFrame.Frame g r.2 ⦄ := by
  have offered := SharedCastSelection.legal_spell decks g before.toCore live priority actions menu
    (.CastTargeted hand payment targets) trivial legal
  have selected := InteractionCastSelection.targeted _ _ _ _ _ hand payment targets offered
  have inside := selected.1
  have handBound : (seat g).hand.length ≤ 40 := by
    have count := SharedInventory.total decks g before.inventory g.actor
    simp only [SharedInventory.inventory,SpellDestroy.seatInventory,List.length_append,
      InteractionInventory.actor_seat] at count
    change (seat g).hand.val.length ≤ 40
    omega
  have registered : ((seat g).hand.val[hand.val]'inside).val < 60 := by
    apply SharedInventory.supported decks g before.inventory g.actor
    have member := List.getElem_mem (l := (seat g).hand.val) inside
    simp [SharedInventory.inventory,SpellDestroy.seatInventory,InteractionInventory.actor_seat,member]
  obtain ⟨next,paid⟩ := InteractionCastSelection.payment (pool g) payment _ selected.2.2.1
  have paidActual : interaction.ManaPool.pay (pool g)
      (Mana.facts ((seat g).hand.val[hand.val]'inside)).cost payment = .ok (some next) := by
    simpa only [_root_.getElem!_pos (seat g).hand.val hand.val inside] using paid
  have empty := TriggerMenu.ordinary_empty g actions (.CastTargeted hand payment targets) live menu legal
    (by simp [TriggerMenu.PlacementChoice])
  have noTriggers := SharedProtocol.empty g.triggers empty
  have holder := protocol.ordinary noTriggers priority
  have capacity := (SharedPotential.capacity g before.spending before.events before.resources.2.1).2
  apply WP.spec_mono (WP.spec_and (WP.spec_and
    (SharedExactStateCasting.targeted decks g hand payment next targets actions before.toExact
      live holder menu legal handBound inside registered capacity paidActual)
    (SharedPotentialCasting.targeted g hand payment next targets actions before.spending
      live holder menu legal handBound inside registered capacity paidActual))
    (InteractionCasting.targeted_cast_with_room g hand payment next targets actions
      live holder menu legal handBound inside registered capacity paidActual))
  rintro r ⟨⟨exactState,budget⟩,_,remaining,stack,removed,pushed,state⟩
  refine ⟨exactState.1,⟨exactState.2,budget.2⟩,?_,?_⟩
  · rw [state]
    exact SharedProtocolFrame.acted g _ protocol noTriggers rfl rfl rfl rfl rfl rfl
  · rw [state]
    refine ⟨⟨rfl,?_⟩,?_,?_⟩
    · intro i
      fin_cases i <;> cases actor : g.actor <;>
        simp [InteractionActivation.seat,OpeningTransition.actorIndex,Array.set_val_eq,actor]
    · intro i
      fin_cases i <;> cases actor : g.actor <;>
        simp [InteractionActivation.seat,OpeningTransition.actorIndex,Array.set_val_eq,actor]
    · intro types
      apply SharedBoardTypeFrames.boards_eq g _ types
      intro i
      fin_cases i <;> cases actor : g.actor <;>
        simp [InteractionActivation.seat,OpeningTransition.actorIndex,Array.set_val_eq,actor]

#print axioms paid
#print axioms targeted
end SharedSpendingCasting
