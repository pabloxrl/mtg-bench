import SharedSpendingActivation
import ActivatedAnnounceEffect

open Aeneas Aeneas.Std mtg_engine
namespace SharedActivationSpec
open OpeningTransition InteractionActivation

@[step] theorem prepares (decks : Player → cards.Deck) (g : Game) (p : Permanent)
    (payment : interaction.ManaPool) (targets : Targets) (ability : activated.Ability)
    (paid : activated.Paid) (actions : alloc.vec.Vec Action)
    (before : SharedSpendingCore.Core decks g) (protocol : SharedProtocol.Valid g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.Activate p.id payment targets ∈ actions.val)
    (present : p ∈ (seat g).board.val) (registered : p.card.val < 52)
    (definition : (Mana.facts p.card).ability = .Activated ability)
    (prepared : activated.Ability.prepare ability (ActivatedSource.snapshot p) (pool g) payment = .ok (some paid))
    (cost : ActivatedCostSpec.Paid ability (ActivatedSource.snapshot p) (pool g) payment paid)
    (targetsLegal : ActivatedMenu.accepted g ability.effect targets = true) :
    Game.apply g g.actor (.Activate p.id payment targets) ⦃ r =>
      ActivatedAnnounceEffect.Effect g p.id payment targets r.2 ⦄ := by
  have empty := TriggerMenu.ordinary_empty g actions (.Activate p.id payment targets) live menu legal
    (by simp [TriggerMenu.PlacementChoice])
  have noTriggers := SharedProtocol.empty g.triggers empty
  have holder := protocol.ordinary noTriggers priority
  have boards := SharedObjectBounds.boards g before.resources.1 before.resources.2.1
  have boardBound : (seat g).board.length ≤ 240 := by
    cases actor : g.actor
    · simpa [seat,actorIndex,actor] using boards 0
    · simpa [seat,actorIndex,actor] using boards 1
  have unique : ∀ a ∈ (seat g).board.val, ∀ b ∈ (seat g).board.val, a.id = b.id → a = b := by
    simpa only [InteractionInventory.actor_seat] using InteractionIdentity.board_unique g before.resources.1 g.actor
  have accessor : activated.Card.activation p.card = .ok (some ability) := by
    simp [activated.Card.activation,Mana.catalog_facts_refines p.card registered,definition]
  have snapshot := ActivatedSource.refines p registered
  have capacity := (SharedPotential.capacity g before.spending before.events before.resources.2.1).2
  apply WP.spec_mono (SharedActivatedExecution.activates g p payment targets ability (ActivatedSource.snapshot p)
    paid actions live holder menu legal boardBound present unique accessor snapshot prepared capacity)
  rintro r ⟨ok,index,stack,selected,result,state⟩
  exact ⟨p,ability,paid,index,stack,present,rfl,definition,cost,targetsLegal,selected,result,state⟩

@[step] theorem announces (decks : Player → cards.Deck) (g : Game)
    (id : U8) (payment : interaction.ManaPool) (targets : Targets) (actions : alloc.vec.Vec Action)
    (before : SharedSpendingCore.Core decks g) (protocol : SharedProtocol.Valid g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (actual : Game.legal_actions g = .ok actions) (hm : Action.Activate id payment targets ∈ actions.val) :
    Game.apply g g.actor (.Activate id payment targets) ⦃ r =>
      ActivatedAnnounceEffect.Effect g id payment targets r.2 ⦄ := by
  have empty := TriggerMenu.ordinary_empty g actions (.Activate id payment targets) live actual hm
    (by simp [TriggerMenu.PlacementChoice])
  have checked := SharedLegalMenu.from_core decks g before.toCore empty live priority
  rw [actual,WP.spec_ok] at checked
  have member : Action.Activate id payment targets ∈ SpellLegalMenu.menu g := by
    rw [← SharedMenuCompatibility.ordinary g]
    simpa only [checked.2] using hm
  have boardMember : Action.Activate id payment targets ∈ (seat g).board.val.flatMap
      (ActivatedOuter.sourceActions g (pool g) (InteractionTargetPool.targets g)) := by
    unfold SpellLegalMenu.menu at member
    split at member
    · exact ActivatedFullMenu.priority_source g id payment targets member
    · exact ActivatedFullMenu.main_source g id payment targets member
  obtain ⟨p,present,ability,definition,chosen⟩ := ActivatedMenuSafety.board_source g (pool g)
    (InteractionTargetPool.targets g) _ _ boardMember
  have catalog : p.card.val < 60 := by
    cases actor : g.actor
    · exact before.board 0 p (by simpa [seat,actorIndex,actor] using present)
    · exact before.board 1 p (by simpa [seat,actorIndex,actor] using present)
  have registered := SharedActivationPrograms.legacy_handle p.card catalog ability definition
  cases effect : ability.effect with
  | Mana kind amount =>
    obtain ⟨ident,_,eligible,payable,manaRoom⟩ := ActivatedMenuSafety.mana_menu g p ability (pool g)
      (InteractionTargetPool.targets g) kind amount id payment targets registered definition effect chosen
    subst id
    obtain ⟨paid,prepared⟩ := ActivatedAnnouncement.mana_preparation p ability kind amount (pool g) payment
      registered definition effect eligible payable manaRoom
    apply prepares decks g p payment targets ability paid actions before protocol priority live actual hm
      present registered definition prepared
    · have shape := ActivatedRegistry.mana_shape p.card registered ability kind amount definition effect
      subst ability
      have zero := ActivatedZeroCost.payable_only_zero (pool g) payment payable
      subst payment
      exact ActivatedCostSpec.mana (ActivatedSource.snapshot p) (pool g) paid eligible payable manaRoom prepared
    · simp [ActivatedMenu.accepted,effect]
  | Program program =>
    obtain ⟨ident,eligible,payable,legal⟩ := ActivatedMenuSafety.program_menu g p ability (pool g)
      (InteractionTargetPool.targets g) program id payment targets effect chosen
    subst id
    obtain ⟨paid,prepared⟩ := ActivatedAnnouncement.preparation p ability program (pool g) payment
      registered definition effect eligible payable
    exact prepares decks g p payment targets ability paid actions before protocol priority live actual hm
      present registered definition prepared
      (ActivatedCostSpec.program ability program (ActivatedSource.snapshot p) (pool g) payment paid
        (ActivatedRegistry.valid p.card registered ability definition) effect eligible payable prepared) legal

#print axioms prepares
#print axioms announces
end SharedActivationSpec
