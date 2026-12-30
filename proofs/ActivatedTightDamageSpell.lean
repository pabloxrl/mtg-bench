import ActivatedTightProgram

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedTightDamageSpell

theorem temporary (limit : Int) (g r : Game) (choices : Targets) (first second : U16)
    (ready : InteractionEffects.Ready g (first.val + second.val))
    (bound : SpellTemporaryBounds.Bounded limit g)
    (effect : InteractionEffects.Effects g choices first second r) : SpellTemporaryBounds.Bounded limit r := by
  cases choices with
  | None => subst r; exact bound
  | One a =>
    exact SpellTemporaryBounds.damage limit g r a first
      (ActivatedDamageBridge.effect g r a first (ActivatedDamageEffects.targets g _ ready) effect) bound
  | Two a b =>
    obtain ⟨middle,one,two⟩ := effect
    have head := SpellTemporaryBounds.damage limit g middle a first
      (ActivatedDamageBridge.effect g middle a first (ActivatedDamageEffects.targets g _ ready) one) bound
    have remaining := InteractionEffects.effect_ready g middle a first second.val ready one
    exact SpellTemporaryBounds.damage limit middle r b second
      (ActivatedDamageBridge.effect middle r b second (ActivatedDamageEffects.targets middle _ remaining) two) head

@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedLiveDomain.Domain decks g) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (ordinary : spell.ability = none) (stack : g.stack.val = rest.val ++ [spell])
    (first second : U16) (definition : (Mana.facts spell.card).ability = .Damage first second) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => ActivatedTightDamage.Tight r ⦄ := by
  have core := domain.combat.turn.state.core
  have geometry := domain.combat.turn.state.geometry
  have member : spell ∈ g.stack.val := by rw [stack]; simp
  have registered := ActivatedOrdinaryBoundary.registered decks g spell core.structural.inventory member ordinary core.structural.legacy
  have boundary := ActivatedOrdinaryBoundary.popped decks g core rest spell stack ordinary geometry.combat geometry.blockers
  obtain ⟨temp,room,lands⟩ := ActivatedBoardFrames.components g core.bounds
  have ready := ActivatedDamageDomain.ready _ spell boundary room _
    (ActivatedDamageDomain.damage_bound spell.card registered first second definition)
  apply WP.spec_mono (ActivatedDamageDomain.resolves decks g core rest spell ordinary stack geometry.combat geometry.blockers first second definition)
  rintro r ⟨pruned,state,_,_,_,_,_,after,effects,post⟩
  have afterState := ActivatedDamageEffects.effects (InteractionStack.popped g rest) after spell.targets first second ready
    ⟨⟨core.structural.identities.below,core.structural.identities.unique⟩,
      ⟨core.resource.nonnegative,core.resource.power,core.resource.toughness⟩,temp,lands,core.plain⟩ effects
  have cards : ∀ i : Fin 2, ∀ p ∈ after.seats.val[i.val].board.val, p.card.val < 52 := by
    intro i p hp
    obtain ⟨old,hold,key⟩ := List.mem_map.mp ((afterState.2.objects i).subset (List.mem_map.mpr ⟨p,hp,rfl⟩))
    have same := congrArg Prod.snd key
    have registered := boundary.cards i old hold
    simp only [SpellObjects.key] at same
    omega
  have tightTemp := temporary 18 (InteractionStack.popped g rest) after spell.targets first second ready
    (ActivatedResource.bounded decks g core.structural.inventory core.resource) effects
  have cleaned := ActivatedDamageBridge.post after pruned spell post cards
  have tight := ActivatedTightDamage.ordinary_post after pruned spell cleaned cards tightTemp afterState.1.lands afterState.1.plain
  rw [state]
  simp only [InteractionDamageResolution.finish]
  split_ifs <;> exact tight

#print axioms temporary
#print axioms resolves
end ActivatedTightDamageSpell
