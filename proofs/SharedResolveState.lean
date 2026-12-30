import SharedCreatureState
import SharedDamageState

open Aeneas Aeneas.Std mtg_engine
namespace SharedResolveState

/-- Every resolver branch in the selected shared registry preserves the object
core. Source provenance derives program domains; physical entry derives ETB
capture/allocation room. Stable marks and combat geometry are control invariants. -/
@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (top : g.stack.val = rest.val ++ [spell]) (before : SharedStateCore.Core decks g)
    (combat : g.combat.length ≤ 240) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => SharedStateCore.Core decks r ⦄ := by
  cases payload : spell.ability with
  | some captured =>
    obtain ⟨id,p⟩ := captured
    exact SharedStateCore.ability decks g rest spell p id payload top before combat blockers
  | none =>
    cases definition : (Mana.facts spell.card).ability
    case Spell p => exact SharedStateCore.ordinary decks g rest spell p payload definition top before combat blockers
    case Damage first second => exact SharedDamageState.resolves decks g rest spell first second payload definition top before combat blockers
    all_goals
      apply SharedCreatureState.resolves decks g before rest spell payload top
      · intro a b; simp [definition]
      · intro p; simp [definition]

#print axioms resolves
end SharedResolveState
