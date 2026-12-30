import ActivatedPotentialFrame
import ActivatedLegalBounds
import ActivatedPotentialResolution

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedPotentialLegal
open OpeningTransition OpeningActions InteractionActivation InteractionManaMenu

@[step] theorem announces (decks : Player → cards.Deck) (g : Game)
    (id : U8) (payment : interaction.ManaPool) (targets : Targets)
    (domain : ActivatedComposition.Domain decks g)
    (budget : ActivatedPotential.Budget g)
    (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (member : Action.Activate id payment targets ∈ SpellLegalMenu.menu g) :
    Game.apply g g.actor (.Activate id payment targets) ⦃ r =>
      r.1 = .Ok () ∧ ActivatedPotential.Budget r.2 ⦄ := by
  have capacity := ActivatedPotential.capacity g budget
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
    obtain ⟨ident,_,eligible,payable,manaRoom⟩ := ActivatedMenuSafety.mana_menu g p ability (pool g)
      (InteractionTargetPool.targets g) kind amount id payment targets registered definition effect chosen
    subst id
    obtain ⟨paid,prepared⟩ := ActivatedAnnouncement.mana_preparation p ability kind amount (pool g) payment
      registered definition effect eligible payable manaRoom
    have shape := ActivatedRegistry.mana_shape p.card registered ability kind amount definition effect
    have empty := ActivatedZeroCost.payable_only_zero (pool g) payment (by simpa [shape,ActivatedMana.basic] using payable)
    have credit := ActivatedPotentialCosts.mana_credit (ActivatedSource.snapshot p) (pool g) paid
      (by simpa [shape] using eligible) manaRoom (by simpa [shape,empty] using prepared)
    have spent : ActivatedPotential.credit paid.tapped + ActivatedPotential.total paid.pool +
        ActivatedPotentialFrame.added ability.effect ≤ ActivatedPotential.credit p.tapped + ActivatedPotential.total (pool g) := by
      simpa [effect,ActivatedPotentialFrame.added,ActivatedSource.snapshot] using credit.le
    exact ActivatedPotentialFrame.preserves g p payment targets ability (ActivatedSource.snapshot p)
      paid actions budget spent live holder actual hm (by omega) present unique
      accessor (ActivatedSource.refines p registered) prepared capacity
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
    exact ActivatedPotentialFrame.preserves g p payment targets ability (ActivatedSource.snapshot p)
      paid actions budget spent live holder actual hm (by omega) present unique
      accessor (ActivatedSource.refines p registered) prepared capacity

@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedComposition.Domain decks g)
    (bounds : ActivatedBoardFrames.Bounded g) (budget : ActivatedPotential.Budget g)
    (counterBound : SpellCounterBound.Bounded 320 g)
    (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (member : Action.Pass ∈ SpellLegalMenu.menu g)
    (passed : g.priority.passed = true) (nonempty : 0 < g.stack.length)
    (topAbility : ∀ (rest : alloc.vec.Vec StackSpell) (spell : StackSpell),
      rest.val ++ [spell] = g.stack.val → ∃ source program, spell.ability = some (source,program))
    (combat : g.combat.length ≤ 40) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedPotential.Budget r.2 ⦄ := by
  obtain ⟨temporary,damageRoom,lands⟩ := ActivatedBoardFrames.components g bounds
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.inventory domain.identities domain.legacy domain.triggers_empty live priority)
  have resolver : ∀ (rest : alloc.vec.Vec StackSpell) (spell : StackSpell),
      rest.val ++ [spell] = g.stack.val →
      Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => ActivatedPotential.Budget r ⦄ := by
    intro rest spell stack
    obtain ⟨source,program,payload⟩ := topAbility rest spell stack
    have present : spell ∈ g.stack.val := by rw [← stack]; simp
    obtain ⟨registered,ability,definition,effect⟩ := domain.payload spell present source program payload
    have selected := ActivatedRegistry.program_shape spell.card registered ability program definition effect
    have boundary := ActivatedDomain.popped decks g domain.inventory domain.allocation domain.identities
      rest spell stack.symm temporary counterBound (by
        intro i p hp
        have card := ActivatedInventory.supported_legacy decks g domain.inventory domain.legacy
          (if i.val = 0 then Player.One else Player.Two) p.card
        apply card
        fin_cases i <;> simp [ActivatedInventory.inventory,InteractionInventory.seatCards,TwoDeck.atPlayer,TwoDeck.player]
        all_goals exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p,hp,rfl⟩)))) combat blockers
    have composition := ActivatedDomain.composition (InteractionStack.popped g rest) spell program boundary selected (ActivatedDamageBound.margin g damageRoom 1 (by decide))
    have stackLength := congrArg List.length stack
    simp only [List.length_append,List.length_cons,List.length_nil] at stackLength
    have poppedBudget : ActivatedPotential.Budget (InteractionStack.popped g rest) := by
      simp only [ActivatedPotential.Budget,ActivatedPotential.potential,InteractionStack.popped,alloc.vec.Vec.length] at budget ⊢
      omega
    exact ActivatedPotentialResolution.resolves (InteractionStack.popped g rest) spell program source payload selected composition poppedBudget
  exact InteractionPass.resolves_actor_stable g actions ActivatedPotential.Budget
    live actual (by simpa only [order] using member) (domain.protocol.owner priority) passed nonempty resolver
    (fun _ _ valid => valid)

#print axioms resolves
#print axioms announces
end ActivatedPotentialLegal
