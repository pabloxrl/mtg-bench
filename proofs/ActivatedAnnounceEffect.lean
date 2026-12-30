import ActivatedCostSpec
import ActivatedGlobalAPI

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedAnnounceEffect
open OpeningTransition OpeningActions InteractionActivation InteractionManaMenu

/-- Source selection, exact cost payment and snapshot capture are independent
    mathematical data. Program effects are absent from this announcement. -/
def Effect (g : Game) (id : U8) (payment : interaction.ManaPool) (targets : Targets) (r : Game) : Prop :=
  ∃ (p : Permanent) (ability : activated.Ability) (paid : activated.Paid)
      (index : Usize) (stack : alloc.vec.Vec StackSpell),
    p ∈ (seat g).board.val ∧ p.id = id ∧ (Mana.facts p.card).ability = .Activated ability ∧
    ActivatedCostSpec.Paid ability (ActivatedSource.snapshot p) (pool g) payment paid ∧
    ActivatedMenu.accepted g ability.effect targets = true ∧
    (seat g).board.val[index.val]? = some p ∧ ActivatedExecution.StackResult g p targets ability.effect stack ∧
    r = {g with
      seats := g.seats.set (actorIndex g.actor)
        {seat g with board := (seat g).board.set index {p with tapped := paid.tapped}},
      mana := g.mana.set (actorIndex g.actor) paid.pool,
      stack, priority := {g.priority with passed := false}}

@[step] theorem announces (decks : Player → cards.Deck) (g : Game)
    (id : U8) (payment : interaction.ManaPool) (targets : Targets)
    (domain : ActivatedComposition.Domain decks g)
    (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (member : Action.Activate id payment targets ∈ SpellLegalMenu.menu g)
    (capacity : g.stack.length < Usize.max) :
    Game.apply g g.actor (.Activate id payment targets) ⦃ r =>
      r.1 = .Ok () ∧ Effect g id payment targets r.2 ⦄ := by
  have holder := domain.protocol.owner priority
  have checked := SpellLegalMenu.from_physical_inventory decks g domain.inventory domain.identities domain.legacy domain.triggers_empty live priority
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _ checked
  have hm : Action.Activate id payment targets ∈ actions.val := by simpa only [order] using member
  have boardMember : Action.Activate id payment targets ∈ (seat g).board.val.flatMap
      (ActivatedOuter.sourceActions g (pool g) (InteractionTargetPool.targets g)) := by
    unfold SpellLegalMenu.menu at member
    split at member
    · exact ActivatedFullMenu.priority_source g id payment targets member
    · exact ActivatedFullMenu.main_source g id payment targets member
  obtain ⟨p,present,ability,definition,chosen⟩ := ActivatedMenuSafety.board_source g (pool g)
    (InteractionTargetPool.targets g) _ _ boardMember
  have registered : p.card.val < 52 := by
    apply ActivatedInventory.supported_legacy decks g domain.inventory domain.legacy g.actor
    simp [ActivatedInventory.inventory,InteractionInventory.seatCards,InteractionInventory.actor_seat]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p,present,rfl⟩)))
  have count := ActivatedInventory.seat_total decks g domain.inventory g.actor
  rw [InteractionInventory.actor_seat] at count
  have unique : ∀ a ∈ (seat g).board.val, ∀ b ∈ (seat g).board.val, a.id = b.id → a = b := by
    simpa only [InteractionInventory.actor_seat] using InteractionIdentity.board_unique g domain.identities g.actor
  have accessor : activated.Card.activation p.card = .ok (some ability) := by
    simp [activated.Card.activation,Mana.catalog_facts_refines p.card registered,definition]
  cases effect : ability.effect with
  | Mana kind amount =>
    obtain ⟨ident,targetNone,eligible,payable,manaRoom⟩ := ActivatedMenuSafety.mana_menu g p ability (pool g)
      (InteractionTargetPool.targets g) kind amount id payment targets registered definition effect chosen
    subst id
    obtain ⟨paid,prepared⟩ := ActivatedAnnouncement.mana_preparation p ability kind amount (pool g) payment
      registered definition effect eligible payable manaRoom
    apply WP.spec_mono (ActivatedExecution.activates g p payment targets ability (ActivatedSource.snapshot p)
      paid actions live holder actual hm (by omega) present unique
      accessor (ActivatedSource.refines p registered) prepared capacity)
    rintro r ⟨ok,index,stack,selected,result,state⟩
    refine ⟨ok,p,ability,paid,index,stack,present,rfl,definition,?_,?_,selected,result,state⟩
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
    apply WP.spec_mono (ActivatedExecution.activates g p payment targets ability (ActivatedSource.snapshot p)
      paid actions live holder actual hm (by omega) present unique
      accessor (ActivatedSource.refines p registered) prepared capacity)
    rintro r ⟨ok,index,stack,selected,result,state⟩
    exact ⟨ok,p,ability,paid,index,stack,present,rfl,definition,
      ActivatedCostSpec.program ability program (ActivatedSource.snapshot p) (pool g) payment paid
        (ActivatedRegistry.valid p.card registered ability definition) effect eligible payable prepared,
      legal,selected,result,state⟩

#print axioms announces
end ActivatedAnnounceEffect
