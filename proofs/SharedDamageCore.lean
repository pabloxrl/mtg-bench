import SharedDamageInventory
import SharedDamageResources
import SharedDamageProvenance

open Aeneas Aeneas.Std mtg_engine
namespace SharedDamageCore

/-- Actual compact damage resolution preserves the shared initialized core.
The arithmetic and cleanup domain is explicit; action/menu closure is separate. -/
@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (first second : U16)
    (ordinary : spell.ability = none)
    (definition : (Mana.facts spell.card).ability = .Damage first second)
    (top : g.stack.val = rest.val ++ [spell]) (before : SharedObjectCore.Core decks g)
    (domain : SharedDamagePost.Composition (InteractionStack.popped g rest) spell first second) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => SharedObjectCore.Core decks r ⦄ := by
  have registered := (before.payloads spell (by rw [top]; simp)).1
  apply WP.spec_mono (WP.spec_and
    (SharedDamageInventory.resolves decks g rest spell first second ordinary registered definition top before.inventory domain)
    (WP.spec_and
      (SharedDamageResources.resolves g rest spell first second ordinary registered definition top
        ⟨before.resources,before.recipe,before.events,before.temporary⟩ domain)
      (SharedDamageProvenance.resolves g rest spell first second ordinary registered definition top
        ⟨before.board,before.pending,before.payloads,before.origins⟩ domain)))
  rintro r ⟨inventory,resources,provenance⟩
  exact ⟨⟨⟨⟨inventory,resources.resources,resources.events,provenance.board⟩,
    resources.recipe,resources.temporary⟩,provenance.pending,provenance.payloads⟩,provenance.origins⟩

#print axioms resolves
end SharedDamageCore
