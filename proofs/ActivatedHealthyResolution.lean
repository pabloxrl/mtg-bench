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
    rest spell stack temporary geometry.combat geometry.blockers
  have before : Valid (InteractionStack.popped g rest) := health
  apply WP.spec_mono (ActivatedResolveEffect.resolves decks g domain geometry rest spell stack)
  intro r effect
  cases payload : spell.ability with
  | some captured =>
    obtain ⟨source,prog⟩ := captured
    simp only [ActivatedResolveEffect.Effect,payload] at effect
    obtain ⟨after,pruned,failed,execution,cleaned,rfl⟩ := effect
    exact program _ after pruned spell prog _ _ failed (types _ before) boundary.cards execution cleaned
  | none =>
    have registered := ActivatedOrdinaryBoundary.registered decks g spell domain.structural.inventory member payload
    simp only [ActivatedResolveEffect.Effect,payload] at effect
    rcases effect with ⟨damage,prog,result⟩ | ⟨first,second,after,pruned,definition,effects,cleaned,rfl⟩ | ⟨prog,after,pruned,failed,definition,execution,cleaned,rfl⟩
    · exact creature _ _ spell before registered damage prog result
    · have ordinary := ActivatedOrdinaryBoundary.popped decks g domain rest spell stack payload geometry.combat geometry.blockers
      have ready := ActivatedDamageDomain.ready _ spell ordinary damageRoom _
        (ActivatedDamageDomain.damage_bound spell.card registered first second definition)
      have stable : ActivatedDamageEffects.Stable (InteractionStack.popped g rest) :=
        ⟨boundary.identities,⟨domain.resource.nonnegative,domain.resource.power,domain.resource.toughness⟩,temporary,lands⟩
      have retained := (ActivatedDamageEffects.effects _ after spell.targets first second ready stable effects).2.objects
      have surviving := damage_post _ pruned spell (SpellBoardTypes.keys _ after (types _ before) retained) cleaned
      apply seats pruned _ surviving
      simp only [InteractionDamageResolution.finish]
      split_ifs <;> rfl
    · exact ordinary_program _ after pruned spell prog _ _ failed (types _ before) boundary.cards execution cleaned

#print axioms resolves
end ActivatedHealthy
