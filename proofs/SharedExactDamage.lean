import SharedExactAllocation
import SharedDamagePost

open Aeneas Aeneas.Std mtg_engine
namespace SharedExactDamage
noncomputable section
open SharedExactAllocation

theorem damage (decks : Player → cards.Deck) (g after : Game) (target : Target) (amount : U16)
    (effect : SpellDamage.Effect g target amount after) (before : Budget decks g) : Budget decks after := by
  have same := SharedCreditsUnchanged.damage g after target amount effect
  simpa only [Budget,same.identity,same.allocation,same.used,same.counters] using before

theorem effects (decks : Player → cards.Deck) (g after : Game) (targets : Targets) (first second : U16)
    (effect : SharedDamageBudget.Effects g targets first second after) (before : Budget decks g) : Budget decks after := by
  cases targets with
  | None => subst after; exact before
  | One target => exact damage decks g after target first effect before
  | Two a b =>
    obtain ⟨middle,one,two⟩ := effect
    exact damage decks middle after b second two (damage decks g middle a first one before)

theorem popped (decks : Player → cards.Deck) (g : Game) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (top : g.stack.val = rest.val ++ [spell]) (before : Budget decks g) : Budget decks (InteractionStack.popped g rest) := by
  simp only [Budget,TokenCapacity.remaining,CounterCapacity.remaining,CounterCapacity.used,
    top,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton] at before
  simp only [Budget,InteractionStack.popped,TokenCapacity.remaining,CounterCapacity.remaining,CounterCapacity.used]
  constructor <;> omega

@[step] theorem resolves (decks : Player → cards.Deck) (g : Game) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (first second : U16) (ordinary : spell.ability = none) (registered : spell.card.val < 60)
    (definition : (Mana.facts spell.card).ability = .Damage first second)
    (top : g.stack.val = rest.val ++ [spell]) (before : Budget decks g)
    (domain : SharedDamagePost.Composition (InteractionStack.popped g rest) spell first second) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Budget decks r ⦄ := by
  apply WP.spec_mono (SharedDamagePost.resolves _ spell first second ordinary registered definition domain)
  rintro r ⟨after,pruned,effect,cleanup,state⟩
  have result := ordinary_cleanup decks after pruned spell cleanup
    (effects decks _ after spell.targets first second effect (popped decks g rest spell top before))
  rw [state]
  unfold InteractionDamageResolution.finish
  split_ifs <;> exact result

#print axioms resolves
end
end SharedExactDamage
