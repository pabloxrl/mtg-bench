import SharedDeclarationFrame
import SharedMenuCompatibility
import SharedSpendingCore
import SharedActivationCore
import SharedPotentialActivation
import SharedProtocolFrame
import ActivatedPotentialLegal

open Aeneas Aeneas.Std mtg_engine
namespace SharedSpendingActivation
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
    (spent : ActivatedPotential.credit paid.tapped + ActivatedPotential.total paid.pool +
      ActivatedPotentialFrame.added ability.effect ≤ ActivatedPotential.credit p.tapped + ActivatedPotential.total (pool g)) :
    Game.apply g g.actor (.Activate p.id payment targets) ⦃ r =>
      r.1 = .Ok () ∧ SharedSpendingCore.Core decks r.2 ∧ SharedProtocol.Valid r.2 ∧ SharedDeclarationFrame.Frame g r.2 ⦄ := by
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
  apply WP.spec_mono (WP.spec_and (WP.spec_and
    (SharedActivationCore.activates decks g p payment targets ability (ActivatedSource.snapshot p)
      paid actions before.toExact live holder menu legal present definition accessor snapshot prepared capacity)
    (SharedPotentialActivation.preserves g p payment targets ability (ActivatedSource.snapshot p)
      paid actions before.spending before.events before.resources.2.1 definition spent
      live holder menu legal boardBound present unique accessor snapshot prepared))
    (SharedActivatedExecution.activates g p payment targets ability (ActivatedSource.snapshot p)
      paid actions live holder menu legal boardBound present unique accessor snapshot prepared capacity))
  rintro r ⟨⟨exactState,budget⟩,_,index,stack,selected,result,state⟩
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
      exact SharedTapBoard.predicates g p index paid selected
        (fun q => SharedBoardTypeFrames.key q = true) (by intros; assumption) types

/-- Menu membership discharges source, tap eligibility, exact payment and mana
overflow conditions for both actual typed activation families. -/
@[step] theorem announces (decks : Player → cards.Deck) (g : Game)
    (id : U8) (payment : interaction.ManaPool) (targets : Targets) (actions : alloc.vec.Vec Action)
    (before : SharedSpendingCore.Core decks g) (protocol : SharedProtocol.Valid g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (actual : Game.legal_actions g = .ok actions) (hm : Action.Activate id payment targets ∈ actions.val) :
    Game.apply g g.actor (.Activate id payment targets) ⦃ r =>
      r.1 = .Ok () ∧ SharedSpendingCore.Core decks r.2 ∧ SharedProtocol.Valid r.2 ∧ SharedDeclarationFrame.Frame g r.2 ⦄ := by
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
    have shape := ActivatedRegistry.mana_shape p.card registered ability kind amount definition effect
    have zero := ActivatedZeroCost.payable_only_zero (pool g) payment (by simpa [shape,ActivatedMana.basic] using payable)
    have credit := ActivatedPotentialCosts.mana_credit (ActivatedSource.snapshot p) (pool g) paid
      (by simpa [shape] using eligible) manaRoom (by simpa [shape,zero] using prepared)
    have spent : ActivatedPotential.credit paid.tapped + ActivatedPotential.total paid.pool +
        ActivatedPotentialFrame.added ability.effect ≤ ActivatedPotential.credit p.tapped + ActivatedPotential.total (pool g) := by
      simpa [effect,ActivatedPotentialFrame.added,ActivatedSource.snapshot] using credit.le
    exact prepares decks g p payment targets ability paid actions before protocol priority live actual hm
      present registered definition prepared spent
  | Program program =>
    obtain ⟨ident,eligible,payable,_⟩ := ActivatedMenuSafety.program_menu g p ability (pool g)
      (InteractionTargetPool.targets g) program id payment targets effect chosen
    subst id
    obtain ⟨paid,prepared⟩ := ActivatedAnnouncement.preparation p ability program (pool g) payment
      registered definition effect eligible payable
    have credit := ActivatedPotentialCosts.program_credit ability program (ActivatedSource.snapshot p)
      (pool g) payment paid (ActivatedRegistry.valid p.card registered ability definition) effect eligible payable
      (ActivatedPotentialCosts.program_cost p.card registered ability program definition effect) prepared
    have spent : ActivatedPotential.credit paid.tapped + ActivatedPotential.total paid.pool +
        ActivatedPotentialFrame.added ability.effect ≤ ActivatedPotential.credit p.tapped + ActivatedPotential.total (pool g) := by
      simpa [effect,ActivatedPotentialFrame.added,ActivatedSource.snapshot] using credit
    exact prepares decks g p payment targets ability paid actions before protocol priority live actual hm
      present registered definition prepared spent

#print axioms prepares
#print axioms announces
end SharedSpendingActivation
