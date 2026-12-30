import ActivatedDamageInvariant

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedAbilityInvariant

@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedInvariant.Domain decks g)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (source : U8) (program : spells.Program)
    (payload : spell.ability = some (source,program))
    (stack : g.stack.val = rest.val ++ [spell])
    (combat : g.combat.length ≤ 40) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 40) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r =>
      ActivatedInvariant.Domain decks (ActivatedClosedStack.closed r) ⦄ := by
  have present : spell ∈ g.stack.val := by rw [stack]; simp
  obtain ⟨registered,ability,definition,effect⟩ := domain.structural.payload spell present source program payload
  have selected := ActivatedRegistry.program_shape spell.card registered ability program definition effect
  obtain ⟨temporary,damageRoom,lands⟩ := ActivatedBoardFrames.components g domain.bounds
  have boundary := ActivatedDomain.popped decks g domain.structural.inventory domain.structural.allocation domain.structural.identities
    rest spell stack temporary (fun i p hp => by have h := domain.plain.2 i p hp; omega) (by
      intro i p hp
      have card := ActivatedInventory.supported_legacy decks g domain.structural.inventory domain.structural.legacy
        (if i.val = 0 then Player.One else Player.Two) p.card
      apply card
      fin_cases i <;> simp [ActivatedInventory.inventory,InteractionInventory.seatCards,TwoDeck.atPlayer,TwoDeck.player]
      all_goals exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p,hp,rfl⟩)))) combat blockers
  have composition := ActivatedDomain.composition (InteractionStack.popped g rest) spell program boundary selected
    (ActivatedDamageBound.margin g damageRoom 1 (by decide))
  have remaining : ActivatedPayload.Supported rest.val := ActivatedPayload.popped rest.val spell (stack ▸ domain.structural.payload)
  have poppedBudget : ActivatedPotential.Budget (InteractionStack.popped g rest) := by
    have stackLength := congrArg List.length stack
    simp only [List.length_append,List.length_cons,List.length_nil] at stackLength
    have budget := domain.potential
    simp only [ActivatedPotential.Budget,ActivatedPotential.potential,InteractionStack.popped,alloc.vec.Vec.length] at budget ⊢
    omega
  apply WP.spec_mono (WP.spec_and
    (LegacyPlain.resolves (InteractionStack.popped g rest) spell source program payload selected composition domain.plain)
    (WP.spec_and
    (TriggerLegacyPrograms.ability_resolves (InteractionStack.popped g rest) spell source program payload composition)
    (WP.spec_and (ActivatedResolutionInvariant.resolves decks (InteractionStack.popped g rest)
      (ActivatedConservation.popped decks g rest spell source program payload stack domain.structural.inventory)
      ⟨domain.structural.identities.below,domain.structural.identities.unique⟩ domain.structural.allocation remaining spell source program payload domain.plain.1 (ActivatedRegistry.no_allocation program selected) composition)
    (WP.spec_and (ActivatedTemporary.resolves 320 (InteractionStack.popped g rest) spell program source payload selected composition temporary)
      (WP.spec_and (ActivatedDamageBound.resolves (InteractionStack.popped g rest) spell program source payload selected composition
          ⟨domain.structural.identities.below,domain.structural.identities.unique⟩ boundary.cards temporary lands domain.plain.2)
        (WP.spec_and (ActivatedPotentialResolution.resolves (InteractionStack.popped g rest) spell program source payload selected composition poppedBudget)
          (ActivatedResourceResolution.resolves (InteractionStack.popped g rest) spell program source payload selected composition
            ⟨domain.resource.nonnegative,domain.resource.power,domain.resource.toughness⟩)))))))
  rintro r ⟨plain,triggerFrame,combined⟩
  obtain ⟨inventory,identity,allocation,payloads,priority,active⟩ := combined.1
  have resource := combined.2.2.2.2
  refine ⟨⟨inventory,⟨identity.below,identity.unique⟩,allocation,payloads,⟨?_,?_⟩,?_,domain.structural.legacy⟩,?_,combined.2.2.2.1,
    ⟨resource.nonnegative,resource.power,resource.toughness⟩,plain⟩
  · change r.priority.active = r.active
    rw [priority,active]
    exact domain.structural.protocol.active
  · intro _
    change r.priority.holder = r.active
    rw [priority,active]
    exact domain.structural.protocol.active
  · change r.triggers.pending.val = []
    rw [triggerFrame]
    exact domain.structural.triggers_empty
  · intro i p hp
    exact ⟨combined.2.1 i p hp,combined.2.2.1.2 i p hp,combined.2.2.1.1 i p hp⟩

#print axioms resolves
end ActivatedAbilityInvariant
