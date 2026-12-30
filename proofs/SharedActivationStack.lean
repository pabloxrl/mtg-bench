import SharedActivationPrograms
import SharedExactState

open Aeneas Aeneas.Std mtg_engine
namespace SharedActivationStack

/-- The selected activated programs draw or deal damage; unlike captured
triggers, announcing them creates no allocation/counter/event credits. -/
theorem pushes (decks : Player → cards.Deck) (g : Game)
    (entry : StackSpell) (stack : alloc.vec.Vec StackSpell) (source : U8)
    (ability : activated.Ability) (program : spells.Program)
    (payload : entry.ability = some (source,program))
    (registered : entry.card.val < 60)
    (definition : (Mana.facts entry.card).ability = .Activated ability)
    (effect : ability.effect = .Program program)
    (pushed : stack.val = g.stack.val ++ [entry])
    (before : SharedExactState.Core decks g) :
    SharedExactState.Core decks {g with stack := stack} := by
  have credits := SharedActivationPrograms.credits entry.card registered ability program definition effect
  have token : TokenCapacity.remaining {g with stack := stack} = TokenCapacity.remaining g := by
    simp [TokenCapacity.remaining,pushed,TokenCapacity.stack,payload,credits.1]
  have counter : CounterCapacity.remaining {g with stack := stack} = CounterCapacity.remaining g := by
    simp [CounterCapacity.remaining,pushed,CounterCapacity.stack,payload,credits.2]
  have events : EventCapacity.remaining {g with stack := stack} = EventCapacity.remaining g := by
    simp [EventCapacity.remaining,pushed,EventCapacity.stack,EventCapacity.card,definition]
  have inventory : SharedInventory.Conserved decks {g with stack := stack} := by
    intro player
    simpa only [SharedInventory.inventory,pushed,ActivatedInventory.append_ability _ entry source program payload player] using before.inventory player
  have used : CounterCapacity.used {g with stack := stack} = CounterCapacity.used g := rfl
  have resources : SharedPostResources.Bundle {g with stack := stack} := by
    refine ⟨⟨before.resources.1.below,before.resources.1.unique⟩,?_,?_⟩
    · simpa only [TokenCapacity.Budget,token] using before.resources.2.1
    · simpa only [CounterCapacity.Budget,counter,used] using before.resources.2.2
  have recipe : SharedRecipeResources.Budget {g with stack := stack} := by
    simpa only [SharedRecipeResources.Budget,token,counter,used] using before.recipe
  have exactBudget : SharedExactAllocation.Budget decks {g with stack := stack} := by
    simpa only [SharedExactAllocation.Budget,token,counter,used] using before.exactBudget
  have eventBudget : EventCapacity.Budget {g with stack := stack} := by
    simpa only [EventCapacity.Budget,events] using before.events
  have object : SharedPayload.Object entry := by
    refine ⟨registered,?_⟩
    intro id p present
    have same : p = program := by
      simp only [payload,Option.some.injEq,Prod.mk.injEq] at present
      exact present.2.symm
    rw [same]
    exact Or.inr ⟨ability,definition,effect⟩
  have payloads : SharedPayload.Supported stack.val := by
    rw [pushed]
    exact SharedPayload.append _ entry before.payloads object
  let recipeCore : SharedRecipeCore.Core decks {g with stack := stack} :=
    ⟨⟨inventory,resources,eventBudget,before.board⟩,recipe,
      ⟨before.temporary.nonnegative,before.temporary.power,before.temporary.toughness⟩⟩
  exact ⟨⟨⟨⟨recipeCore,before.pending,payloads⟩,before.origins⟩,before.stable,before.lands⟩,exactBudget⟩

#print axioms pushes
end SharedActivationStack
