import SharedDamageReady
import SharedStable

open Aeneas Aeneas.Std mtg_engine
namespace SharedDamageStable

theorem catalog (card : cards.Card) (registered : card.val < 60) (first second : U16)
    (definition : (Mana.facts card).ability = .Damage first second) : first.val + second.val ≤ 3 := by
  have all : ∀ i : Fin 60, ∀ facts : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok facts →
      ∀ a b, facts.ability = .Damage a b → a.val + b.val ≤ 3 := by
    intro i facts hf a b definition
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
      subst facts <;> simp at definition
    all_goals rcases definition with ⟨rfl,rfl⟩; decide
  exact all ⟨card.val,registered⟩ (Mana.facts card) (Mana.expanded_facts_refines card registered)
    first second definition

theorem ready (decks : Player → cards.Deck) (g : Game) (spell : StackSpell) (first second : U16)
    (before : SharedObjectCore.Core decks g) (registered : spell.card.val < 60)
    (definition : (Mana.facts spell.card).ability = .Damage first second)
    (stable : SharedStable.Stable g) (lands : SharedStable.LandsZero g) :
    SharedDamageBudget.Ready g (first.val + second.val) := by
  have deaths := SharedRecipeReadiness.deaths decks g before.toRecipe
  have marks := SharedStable.marks decks g before.toRecipe stable lands
  have amount := catalog spell.card registered first second definition
  intro i
  refine ⟨deaths.boards i,deaths.cards i,deaths.identities i,?_,deaths.toughness i,?_⟩
  · fin_cases i
    · exact InteractionIdentity.board_unique g before.resources.1 .One
    · exact InteractionIdentity.board_unique g before.resources.1 .Two
  · intro p hp
    have bound := marks i p hp
    omega

/-- Stable decision states discharge compact damage arithmetic and all cleanup
readiness. Combat-vector geometry remains an explicit control invariant. -/
@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (first second : U16)
    (ordinary : spell.ability = none)
    (definition : (Mana.facts spell.card).ability = .Damage first second)
    (top : g.stack.val = rest.val ++ [spell]) (before : SharedObjectCore.Core decks g)
    (stable : SharedStable.Stable g) (lands : SharedStable.LandsZero g)
    (combat : g.combat.length ≤ 240) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => SharedObjectCore.Core decks r ⦄ := by
  have registered := (before.payloads spell (by rw [top]; simp)).1
  exact SharedDamageCore.resolves decks g rest spell first second ordinary definition top before
    (SharedDamageReady.composition decks g rest spell first second ordinary top before
      (ready decks g spell first second before registered definition stable lands) combat blockers)

#print axioms catalog
#print axioms resolves
end SharedDamageStable
