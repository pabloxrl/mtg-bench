import ActivatedBoardFrames
import ActivatedLegalComposition
import ActivatedClosedStack

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedLegalBounds
open OpeningTransition OpeningActions InteractionActivation InteractionManaMenu

@[step] theorem board_preserves (decks : Player → cards.Deck) (g : Game)
    (id : U8) (payment : interaction.ManaPool) (targets : Targets)
    (domain : ActivatedComposition.Domain decks g)
    (predicate : Permanent → Prop)
    (stable : ∀ p tapped, predicate p → predicate {p with tapped})
    (boards : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, predicate p)
    (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (member : Action.Activate id payment targets ∈ SpellLegalMenu.menu g)
    (capacity : g.stack.length < Usize.max) :
    Game.apply g g.actor (.Activate id payment targets) ⦃ r =>
      r.1 = .Ok () ∧ (∀ i : Fin 2, ∀ p ∈ r.2.seats.val[i.val].board.val, predicate p) ⦄ := by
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
    exact ActivatedBoardFrames.preserves g p payment targets ability (ActivatedSource.snapshot p)
      paid actions predicate stable boards live holder actual hm (by omega) present unique
      accessor (ActivatedSource.refines p registered) prepared capacity
  | Program program =>
    obtain ⟨ident,eligible,payable,_⟩ := ActivatedMenuSafety.program_menu g p ability (pool g)
      (InteractionTargetPool.targets g) program id payment targets effect chosen
    subst id
    obtain ⟨paid,prepared⟩ := ActivatedAnnouncement.preparation p ability program (pool g) payment
      registered definition effect eligible payable
    exact ActivatedBoardFrames.preserves g p payment targets ability (ActivatedSource.snapshot p)
      paid actions predicate stable boards live holder actual hm (by omega) present unique
      accessor (ActivatedSource.refines p registered) prepared capacity

@[step] theorem announces (decks : Player → cards.Deck) (g : Game)
    (id : U8) (payment : interaction.ManaPool) (targets : Targets)
    (domain : ActivatedComposition.Domain decks g) (bounds : ActivatedBoardFrames.Bounded g)
    (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (member : Action.Activate id payment targets ∈ SpellLegalMenu.menu g)
    (capacity : g.stack.length < Usize.max) :
    Game.apply g g.actor (.Activate id payment targets) ⦃ r =>
      r.1 = .Ok () ∧ ActivatedComposition.Domain decks r.2 ∧ ActivatedBoardFrames.Bounded r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (ActivatedLegalComposition.announces decks g id payment targets domain live priority member capacity)
    (board_preserves decks g id payment targets domain ActivatedBoardFrames.Bounds
      ActivatedBoardFrames.bounds_stable bounds live priority member capacity))
  intro r h
  exact ⟨h.1.1,h.1.2,h.2.2⟩

@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedComposition.Domain decks g)
    (bounds : ActivatedBoardFrames.Bounded g)
    (physical : SpellPhysical.Physical g) (zeroCounters : SpellCounterBound.Bounded 0 g)
    (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (member : Action.Pass ∈ SpellLegalMenu.menu g)
    (passed : g.priority.passed = true) (nonempty : 0 < g.stack.length)
    (topAbility : ∀ (rest : alloc.vec.Vec StackSpell) (spell : StackSpell),
      rest.val ++ [spell] = g.stack.val → ∃ source program, spell.ability = some (source,program))
    (combat : g.combat.length ≤ 40) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedComposition.Domain decks r.2 ∧ ActivatedBoardFrames.Bounded r.2 ⦄ := by
  obtain ⟨temporary,damageRoom,lands⟩ := ActivatedBoardFrames.components g bounds
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g domain.inventory domain.identities domain.legacy domain.triggers_empty live priority)
  have resolver : ∀ (rest : alloc.vec.Vec StackSpell) (spell : StackSpell),
      rest.val ++ [spell] = g.stack.val →
      Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => ActivatedComposition.Domain decks (ActivatedClosedStack.closed r) ∧ ActivatedBoardFrames.Bounded (ActivatedClosedStack.closed r) ⦄ := by
    intro rest spell stack
    obtain ⟨source,program,payload⟩ := topAbility rest spell stack
    have present : spell ∈ g.stack.val := by rw [← stack]; simp
    obtain ⟨registered,ability,definition,effect⟩ := domain.payload spell present source program payload
    have selected := ActivatedRegistry.program_shape spell.card registered ability program definition effect
    have boundary := ActivatedDomain.popped decks g domain.inventory domain.allocation domain.identities
      rest spell stack.symm temporary (fun i p hp => by have h := zeroCounters i p hp; omega) (by
        intro i p hp
        have card := ActivatedInventory.supported_legacy decks g domain.inventory domain.legacy
          (if i.val = 0 then Player.One else Player.Two) p.card
        apply card
        fin_cases i <;> simp [ActivatedInventory.inventory,InteractionInventory.seatCards,TwoDeck.atPlayer,TwoDeck.player]
        all_goals exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p,hp,rfl⟩)))) combat blockers
    have composition := ActivatedDomain.composition (InteractionStack.popped g rest) spell program boundary selected (ActivatedDamageBound.margin g damageRoom 1 (by decide))
    have remaining : ActivatedPayload.Supported rest.val := by
      apply ActivatedPayload.popped rest.val spell
      rw [stack]; exact domain.payload
    have cards := boundary.cards
    apply WP.spec_mono (WP.spec_and
      (TriggerLegacyPrograms.ability_resolves (InteractionStack.popped g rest) spell source program payload composition)
      (WP.spec_and (ActivatedResolutionInvariant.resolves decks (InteractionStack.popped g rest)
      (ActivatedConservation.popped decks g rest spell source program payload stack.symm domain.inventory)
      ⟨domain.identities.below,domain.identities.unique⟩ domain.allocation remaining spell source program payload physical (ActivatedRegistry.no_allocation program selected) composition)
      (WP.spec_and (ActivatedTemporary.resolves 320 (InteractionStack.popped g rest) spell program source payload selected composition temporary)
        (ActivatedDamageBound.resolves (InteractionStack.popped g rest) spell program source payload selected composition
          ⟨domain.identities.below,domain.identities.unique⟩ cards temporary lands zeroCounters))))
    rintro r ⟨triggerFrame,combined⟩
    have h := combined.1
    constructor
    · refine ⟨h.1,⟨h.2.1.below,h.2.1.unique⟩,h.2.2.1,h.2.2.2.1,⟨?_,?_⟩,?_,domain.legacy⟩
      · change r.priority.active = r.active
        rw [h.2.2.2.2.1,h.2.2.2.2.2]
        exact domain.protocol.active
      · intro _
        change r.priority.holder = r.active
        rw [h.2.2.2.2.1,h.2.2.2.2.2]
        exact domain.protocol.active
      · change r.triggers.pending.val = []
        rw [triggerFrame]
        exact domain.triggers_empty
    · intro i p hp
      exact ⟨combined.2.1 i p hp,combined.2.2.2 i p hp,combined.2.2.1 i p hp⟩
  apply WP.spec_mono (InteractionPass.resolves g actions (fun r => ActivatedComposition.Domain decks (ActivatedClosedStack.closed r) ∧ ActivatedBoardFrames.Bounded (ActivatedClosedStack.closed r))
    live actual (by simpa only [order] using member) (domain.protocol.owner priority) passed nonempty resolver (fun _ h => h.1.triggers_empty))
  intro r h
  obtain ⟨ok,resolved,valid,state⟩ := h
  rw [state]
  exact ⟨ok,valid⟩

#print axioms resolves
#print axioms board_preserves
#print axioms announces
end ActivatedLegalBounds
