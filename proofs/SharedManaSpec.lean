import SharedSpendingMana

open Aeneas Aeneas.Std mtg_engine
namespace SharedManaSpec
open InteractionActivation OpeningTransition

@[step] theorem activates (decks : Player → cards.Deck) (g : Game) (id : U8)
    (actions : alloc.vec.Vec Action) (before : SharedSpendingCore.Core decks g)
    (protocol : SharedProtocol.Valid g) (priority : InteractionInvariant.HasPriority g)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.ActivateMana id ∈ actions.val) :
    Game.apply g g.actor (.ActivateMana id) ⦃ r =>
      InteractionManaInvariant.Effect g id r.2 ⦄ := by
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
  obtain ⟨q,present,ident,available⟩ := (InteractionManaMenu.menu_membership _ _ _).mp source
  have same : p = q := unique p (List.mem_of_getElem? selected) q present (identity.trans ident.symm)
  refine ⟨index,p,next,selected,identity,same ▸ available,coordinates,?_⟩
  obtain ⟨indexBound,value⟩ := List.getElem?_eq_some_iff.mp selected
  have board : (seat g).board.set index {p with tapped := true} =
      (Deployment.tapSeat (seat g) [index.val]).board := by
    apply (alloc.vec.Vec.eq_iff _ _).mpr
    simp only [alloc.vec.Vec.set_val_eq,Deployment.tapSeat,alloc.vec.Vec.from_val]
    have step := Deployment.tapped_push (seat g).board.val [] index.val indexBound
    simpa only [Deployment.tapped_nil,value,List.nil_append] using step
  rw [state,board]
  rfl

#print axioms activates
end SharedManaSpec
