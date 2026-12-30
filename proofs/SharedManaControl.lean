import SharedDeclarationControl
import SharedMenuMembership
import SharedSpendingCore
import SharedManaCore
import SharedPotentialMana
import SharedProtocolFrame
import InteractionManaInvariant

open Aeneas Aeneas.Std mtg_engine
namespace SharedManaControl
open InteractionActivation OpeningTransition

/-- The selected legal action supplies a real untapped basic-land source.
Token-bearing board bounds and uniqueness come from the initialized core. -/
@[step] theorem activates (decks : Player → cards.Deck) (g : Game) (id : U8)
    (actions : alloc.vec.Vec Action) (before : SharedSpendingCore.Core decks g)
    (protocol : SharedProtocol.Valid g) (priority : InteractionInvariant.HasPriority g)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.ActivateMana id ∈ actions.val) :
    Game.apply g g.actor (.ActivateMana id) ⦃ r =>
      r.1 = .Ok () ∧ SharedDeclarationControl.Frame g r.2 ⦄ := by
  have empty := TriggerMenu.ordinary_empty g actions (.ActivateMana id) live menu legal
    (by simp [TriggerMenu.PlacementChoice])
  have checked := SharedLegalMenu.from_core decks g before.toCore empty live priority
  rw [menu,WP.spec_ok] at checked
  have member : Action.ActivateMana id ∈ SharedLegalMenu.menu g := by simpa only [checked.2] using legal
  have classified := SharedMenuMembership.member decks g before.toCore (.ActivateMana id) member
  have source := InteractionManaInvariant.source
    (SharedMenuMembership.ordinary g (.ActivateMana id) classified (by intros; simp))
  have noTriggers := SharedProtocol.empty g.triggers empty
  have holder := protocol.ordinary noTriggers priority
  have boards := SharedObjectBounds.boards g before.resources.1 before.resources.2.1
  have boardBound : (seat g).board.length ≤ 240 := by
    cases actor : g.actor
    · simpa [seat,actorIndex,actor] using boards 0
    · simpa [seat,actorIndex,actor] using boards 1
  have unique : ∀ a ∈ (seat g).board.val, ∀ b ∈ (seat g).board.val, a.id = b.id → a = b := by
    simpa only [InteractionInventory.actor_seat] using InteractionIdentity.board_unique g before.resources.1 g.actor
  apply WP.spec_mono (SharedManaExecution.activates g id actions live holder menu legal boardBound unique source)
  rintro r ⟨ok,index,p,next,selected,identity,coordinates,state⟩
  refine ⟨ok,?_⟩
  rw [state]
  have frame := SharedDeclarationControl.tapped g p index ⟨next,true⟩ selected
  exact ⟨frame.active,frame.combat,frame.objects⟩

#print axioms activates
end SharedManaControl
