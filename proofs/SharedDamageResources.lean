import SharedDamagePost
import SharedRecipeResources
import SharedEventProgram
import SharedTemporaryResolution

open Aeneas Aeneas.Std mtg_engine
namespace SharedDamageResources
noncomputable section

structure Bundle (g : Game) : Prop where
  resources : SharedPostResources.Bundle g
  recipe : SharedRecipeResources.Budget g
  events : EventCapacity.Budget g
  temporary : SpellResource.Budget g

theorem damage (g after : Game) (target : Target) (amount : U16)
    (effect : SpellDamage.Effect g target amount after) (before : Bundle g) : Bundle after := by
  have same := SharedCreditsUnchanged.damage g after target amount effect
  have retained := SpellObjects.damage g after target amount effect
  have fresh : InteractionIdentity.Fresh after := by
    apply InteractionIdentity.retained g after before.resources.1 same.identity
    have sub := (retained 0).append (retained 1)
    simpa [InteractionIdentity.ids,SpellObjects.key,List.map_append,List.map_map,Function.comp_def]
      using sub.map Prod.fst
  refine ⟨⟨fresh,?_,?_⟩,?_,?_,?_⟩
  · simpa only [TokenCapacity.Budget,same.identity,same.allocation] using before.resources.2.1
  · simpa only [CounterCapacity.Budget,same.used,same.counters] using before.resources.2.2
  · simpa only [SharedRecipeResources.Budget,same.identity,same.allocation,same.used,same.counters] using before.recipe
  · simpa only [EventCapacity.Budget,SharedEventFrames.damage g after target amount effect] using before.events
  · exact ActivatedResourceResolution.growth g after
      (SharedTemporaryInstruction.damage g after target amount effect before.temporary.nonnegative) before.temporary

theorem effects (g after : Game) (targets : Targets) (first second : U16)
    (effect : SharedDamageBudget.Effects g targets first second after) (before : Bundle g) : Bundle after := by
  cases targets with
  | None => subst after; exact before
  | One target => exact damage g after target first effect before
  | Two a b =>
    obtain ⟨middle,one,two⟩ := effect
    exact damage middle after b second two (damage g middle a first one before)

theorem popped (g : Game) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (top : g.stack.val = rest.val ++ [spell]) (before : Bundle g) : Bundle (InteractionStack.popped g rest) := by
  have token := before.resources.2.1
  have counter := before.resources.2.2
  have recipe := before.recipe
  have events := before.events
  simp only [TokenCapacity.Budget,CounterCapacity.Budget,SharedRecipeResources.Budget,
    EventCapacity.Budget,TokenCapacity.remaining,CounterCapacity.remaining,CounterCapacity.used,
    EventCapacity.remaining,top,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton] at token counter recipe events
  refine ⟨⟨⟨before.resources.1.below,before.resources.1.unique⟩,?_,?_⟩,?_,?_,⟨before.temporary.nonnegative,before.temporary.power,before.temporary.toughness⟩⟩
  all_goals
    simp only [InteractionStack.popped,TokenCapacity.Budget,CounterCapacity.Budget,
      SharedRecipeResources.Budget,EventCapacity.Budget,TokenCapacity.remaining,
      CounterCapacity.remaining,CounterCapacity.used,EventCapacity.remaining]
  all_goals omega

theorem post (g pruned : Game) (spell : StackSpell)
    (effect : SharedOrdinaryPost.Post g spell pruned) (before : Bundle g) : Bundle pruned := by
  refine ⟨SharedPostResources.ordinary_cleanup g pruned spell effect before.resources,
    SharedRecipeResources.ordinary_cleanup g pruned spell effect before.recipe,?_,?_⟩
  · simpa only [EventCapacity.Budget,SharedEventProgram.ordinary_cleanup g pruned spell effect] using before.events
  · exact ActivatedResourceResolution.growth g pruned
      (SharedTemporaryPost.ordinary g pruned spell effect before.temporary.nonnegative) before.temporary

@[step] theorem resolves (g : Game) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (first second : U16) (ordinary : spell.ability = none) (registered : spell.card.val < 60)
    (definition : (Mana.facts spell.card).ability = .Damage first second)
    (top : g.stack.val = rest.val ++ [spell]) (before : Bundle g)
    (domain : SharedDamagePost.Composition (InteractionStack.popped g rest) spell first second) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Bundle r ⦄ := by
  apply WP.spec_mono (SharedDamagePost.resolves _ spell first second ordinary registered definition domain)
  rintro r ⟨after,pruned,effect,cleanup,state⟩
  have result := post after pruned spell cleanup
    (effects _ after spell.targets first second effect (popped g rest spell top before))
  rw [state]
  unfold InteractionDamageResolution.finish
  split_ifs <;> exact ⟨⟨⟨result.resources.1.below,result.resources.1.unique⟩,result.resources.2⟩,result.recipe,result.events,
    ⟨result.temporary.nonnegative,result.temporary.power,result.temporary.toughness⟩⟩

#print axioms resolves
end
end SharedDamageResources
