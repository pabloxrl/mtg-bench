import SharedSpendingLand
import DeploymentAPI

open Aeneas Aeneas.Std mtg_engine
namespace SharedLandSpec
open InteractionActivation OpeningTransition

@[step] theorem plays (decks : Player → cards.Deck) (g : Game) (hand : Usize)
    (actions : alloc.vec.Vec Action) (before : SharedSpendingCore.Core decks g)
    (protocol : SharedProtocol.Valid g) (priority : InteractionInvariant.HasPriority g)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.PlayLand hand ∈ actions.val) :
    Game.apply g g.actor (.PlayLand hand) ⦃ r =>
      DeploymentAPI.Effect g hand true [] r.2 ⦄ := by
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
  apply WP.spec_mono (SharedLand.plays g hand actions live holder menu legal handBound inside boardBound identity)
  rintro r ⟨ok,remaining,board,next,removed,appended,advanced,state⟩
  unfold DeploymentAPI.Effect DeploymentAPI.entry
  rw [← DeploymentAPI.activation_seat]
  refine ⟨rfl,rfl,remaining,board,next,removed,?_,advanced,state⟩
  simpa only [_root_.getElem!_pos (seat g).hand.val hand.val inside] using appended

#print axioms plays
end SharedLandSpec
