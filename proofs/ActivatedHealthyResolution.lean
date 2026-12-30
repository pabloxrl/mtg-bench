import ActivatedHealthyCreature

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedHealthy

@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedInvariant.Domain decks g) (geometry : ActivatedGeometry.Bounded g)
    (health : Valid g) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (stack : g.stack.val = rest.val ++ [spell]) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Valid r ⦄ := by
  have member : spell ∈ g.stack.val := by rw [stack]; simp
  obtain ⟨temporary,damageRoom,lands⟩ := ActivatedBoardFrames.components g domain.bounds
  have boundary := ActivatedDomain.popped decks g domain.structural.inventory domain.structural.allocation domain.structural.identities
    rest spell stack temporary (fun i p hp => by have h := domain.plain.2 i p hp; omega) (by

      intro i p hp

      have card := ActivatedInventory.supported_legacy decks g domain.structural.inventory domain.structural.legacy

        (if i.val = 0 then Player.One else Player.Two) p.card

      apply card

      fin_cases i <;> simp [ActivatedInventory.inventory,InteractionInventory.seatCards,TwoDeck.atPlayer,TwoDeck.player]

      all_goals exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p,hp,rfl⟩)))) geometry.combat geometry.blockers
  have before : Valid (InteractionStack.popped g rest) := health
  apply WP.spec_mono (ActivatedResolveEffect.resolves decks g domain geometry rest spell stack)
  intro r effect
  cases payload : spell.ability with
  | some captured =>
    obtain ⟨source,prog⟩ := captured
    simp only [ActivatedResolveEffect.Effect,payload] at effect
    obtain ⟨after,pruned,failed,execution,cleaned,rfl⟩ := effect
    obtain ⟨registered,ability,definition,effect⟩ := domain.structural.payload spell member source prog payload
    have selected := ActivatedRegistry.program_shape spell.card registered ability prog definition effect
    exact program _ after pruned spell prog _ _ failed (types _ before) boundary.cards
      (ActivatedRegistry.no_allocation prog selected) execution cleaned
  | none =>
    have registered := ActivatedOrdinaryBoundary.registered decks g spell domain.structural.inventory member payload domain.structural.legacy
    simp only [ActivatedResolveEffect.Effect,payload] at effect
    rcases effect with ⟨damage,prog,result⟩ | ⟨first,second,after,pruned,definition,effects,cleaned,rfl⟩ | ⟨prog,after,pruned,failed,definition,execution,cleaned,rfl⟩
    · exact creature _ _ spell before registered damage prog result
    · have ordinary := ActivatedOrdinaryBoundary.popped decks g domain rest spell stack payload geometry.combat geometry.blockers
      have ready := ActivatedDamageDomain.ready _ spell ordinary damageRoom _
        (ActivatedDamageDomain.damage_bound spell.card registered first second definition)
      have stable : ActivatedDamageEffects.Stable (InteractionStack.popped g rest) :=
        ⟨boundary.identities,⟨domain.resource.nonnegative,domain.resource.power,domain.resource.toughness⟩,temporary,lands,domain.plain⟩
      have retained := (ActivatedDamageEffects.effects _ after spell.targets first second ready stable effects).2.objects
      have surviving := damage_post _ pruned spell (SpellBoardTypes.keys _ after (types _ before) retained) cleaned
      apply seats pruned _ surviving
      simp only [InteractionDamageResolution.finish]
      split_ifs <;> rfl
    · exact ordinary_program _ after pruned spell prog _ _ failed (types _ before) boundary.cards (SpellNoAllocation.ordinary spell.card registered prog definition) execution cleaned

#print axioms resolves
end ActivatedHealthy
