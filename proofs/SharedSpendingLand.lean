import SharedBoardTypeResolver
import SharedDeclarationFrame
import SharedMenuMembership
import SharedSpendingCore
import SharedStateLand
import SharedExactLand
import SharedPotentialLand
import SharedProtocolFrame
import SharedLandCatalog

open Aeneas Aeneas.Std mtg_engine
namespace SharedSpendingLand
open InteractionActivation OpeningTransition

/-- Land play consumes a physical card and one fresh identity. The actual
menu supplies land typing/index; no finite-card bound is imposed on tokens. -/
@[step] theorem plays (decks : Player → cards.Deck) (g : Game) (hand : Usize)
    (actions : alloc.vec.Vec Action) (before : SharedSpendingCore.Core decks g)
    (protocol : SharedProtocol.Valid g) (priority : InteractionInvariant.HasPriority g)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.PlayLand hand ∈ actions.val) :
    Game.apply g g.actor (.PlayLand hand) ⦃ r =>
      r.1 = .Ok () ∧ SharedSpendingCore.Core decks r.2 ∧ SharedProtocol.Valid r.2 ∧ SharedDeclarationFrame.Frame g r.2 ⦄ := by
  have empty := TriggerMenu.ordinary_empty g actions (.PlayLand hand) live menu legal
    (by simp [TriggerMenu.PlacementChoice])
  have checked := SharedLegalMenu.from_core decks g before.toCore empty live priority
  rw [menu,WP.spec_ok] at checked
  have member : Action.PlayLand hand ∈ SharedLegalMenu.menu g := by simpa only [checked.2] using legal
  have classified := SharedMenuMembership.member decks g before.toCore (.PlayLand hand) member
  have ordinary := SharedMenuMembership.ordinary g (.PlayLand hand) classified (by intros; simp)
  have handBound : (seat g).hand.length ≤ 40 := by
    have count := SharedInventory.total decks g before.inventory g.actor
    simp only [SharedInventory.inventory,SpellDestroy.seatInventory,List.length_append,
      InteractionInventory.actor_seat] at count
    change (seat g).hand.val.length ≤ 40
    omega
  obtain ⟨_,card,selected,land,_⟩ := InteractionMainMenu.land_member g hand handBound ordinary
  have inside : hand.val < (seat g).hand.length := (List.getElem?_eq_some_iff.mp selected).1
  have chosen : (seat g).hand.val[hand.val]'inside = card := by
    simpa only [List.getElem?_eq_getElem inside,Option.some.injEq] using selected
  have registered : card.val < 60 := by
    apply SharedInventory.supported decks g before.inventory g.actor
    have present := List.mem_of_getElem? selected
    simp only [SharedInventory.inventory,SpellDestroy.seatInventory,InteractionInventory.actor_seat,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl present)))
  obtain ⟨color,definition⟩ := SharedLandCatalog.basic card registered land
  have registered' : ((seat g).hand.val[hand.val]'inside).val < 60 := by rw [chosen]; exact registered
  have definition' : (Mana.facts ((seat g).hand.val[hand.val]'inside)).ability = .BasicMana color := by
    rw [chosen]; exact definition
  have noTriggers := SharedProtocol.empty g.triggers empty
  have holder := protocol.ordinary noTriggers priority
  have boards := SharedObjectBounds.boards g before.resources.1 before.resources.2.1
  have boardBound : (seat g).board.length ≤ 240 := by
    cases actor : g.actor
    · simpa [seat,actorIndex,actor] using boards 0
    · simpa [seat,actorIndex,actor] using boards 1
  have identity : g.next_id.val < 255 := by have bound := before.recipe.1; omega
  apply WP.spec_mono (WP.spec_and (WP.spec_and (WP.spec_and
    (SharedStateLand.plays decks g hand actions before.toState live holder menu legal
      handBound inside boardBound registered' color definition')
    (SharedExactLand.plays decks g hand actions before.exactBudget live holder menu legal
      handBound inside boardBound color definition'))
    (SharedPotentialLand.plays g hand actions before.spending live holder menu legal handBound inside boardBound identity))
    (SharedLand.plays g hand actions live holder menu legal handBound inside boardBound identity))
  rintro r ⟨⟨⟨stateCore,exactBudget⟩,spending⟩,_,remaining,board,next,removed,appended,advanced,state⟩
  refine ⟨stateCore.1,⟨⟨stateCore.2,exactBudget.2⟩,spending.2⟩,?_,?_⟩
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
      have fresh := SharedBoardTypeResolver.newborn _ registered'
        (by intro a b; rw [definition']; simp) (by intro p; rw [definition']; simp) g.next_id
      have appendedTypes := SharedBoardTypeResolver.allocated g g.actor board
        (SharedCreatureState.newborn g.next_id ((seat g).hand.val[hand.val]'inside)) types fresh
        (by simpa only [InteractionInventory.actor_seat,SharedCreatureState.newborn] using appended)
      intro i
      fin_cases i <;> cases actor : g.actor
      all_goals first
        | simpa [InteractionActivation.seat,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,actor] using appendedTypes 0
        | simpa [InteractionActivation.seat,OpeningTransition.actorIndex,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,actor] using appendedTypes 1

#print axioms plays
end SharedSpendingLand
