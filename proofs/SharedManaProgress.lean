import SharedTapProgress
import SharedSpendingMana

open Aeneas Aeneas.Std mtg_engine
namespace SharedManaProgress
open OpeningTransition InteractionActivation
open ActivatedPotential (total credit)
noncomputable section

@[step] theorem activates (g : Game) (id : U8) (actions : alloc.vec.Vec Action)
    (live : g.outcome = none) (holder : g.priority.holder = g.actor)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.ActivateMana id ∈ actions.val)
    (boardBound : (seat g).board.length ≤ 240)
    (unique : ∀ a ∈ (seat g).board.val, ∀ b ∈ (seat g).board.val, a.id = b.id → a = b)
    (available : Action.ActivateMana id ∈ InteractionManaMenu.menu (pool g) (seat g).board.val) :
    Game.apply g g.actor (.ActivateMana id) ⦃ r => SharedProgressRank.withPass r.2 < SharedProgressRank.withPass g ⦄ := by
  apply WP.spec_mono (SharedManaExecution.activates g id actions live holder menu legal boardBound unique available)
  rintro r ⟨ok,index,p,next,selected,identity,coordinates,state⟩
  obtain ⟨q,present,identity',usable⟩ := (InteractionManaMenu.menu_membership _ _ _).mp available
  have same : p = q := unique p (List.mem_of_getElem? selected) q present (identity.trans identity'.symm)
  have untapped : p.tapped = false := by simpa [same] using usable.2.1
  have produced : total next = total (pool g) + 1 := by
    have length : (InteractionMana.amounts (pool g)).length = 6 := by simp [InteractionMana.amounts]
    cases color : (Mana.facts p.card).color <;>
      simp [InteractionManaMenu.kind,color] at coordinates
    all_goals simp [total,coordinates,length] <;> omega
  rw [state]
  exact SharedTapProgress.mana g p index next selected untapped produced

@[step] theorem legal (decks : Player → cards.Deck) (g : Game) (id : U8)
    (actions : alloc.vec.Vec Action) (before : SharedSpendingCore.Core decks g)
    (protocol : SharedProtocol.Valid g) (priority : InteractionInvariant.HasPriority g)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.ActivateMana id ∈ actions.val) :
    Game.apply g g.actor (.ActivateMana id) ⦃ r =>
      SharedProgressRank.withPass r.2 < SharedProgressRank.withPass g ⦄ := by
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
  exact activates g id actions live holder menu legal boardBound unique source

#print axioms activates
#print axioms legal
end
end SharedManaProgress
