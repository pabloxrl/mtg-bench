import SharedProgramStable
import SharedDamageStable
import SharedCreatureCore

open Aeneas Aeneas.Std mtg_engine
namespace SharedResolveCore

/-- Every resolver branch in the selected shared registry preserves the object
core. Source provenance derives program domains; physical entry derives ETB
capture/allocation room. Stable marks and combat geometry are control invariants. -/
@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (top : g.stack.val = rest.val ++ [spell]) (before : SharedObjectCore.Core decks g)
    (stable : SharedStable.Stable g) (lands : SharedStable.LandsZero g)
    (combat : g.combat.length ≤ 240) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => SharedObjectCore.Core decks r ⦄ := by
  cases payload : spell.ability with
  | some captured =>
    obtain ⟨id,p⟩ := captured
    exact SharedProgramStable.ability decks g rest spell p id payload top before stable lands combat blockers
  | none =>
    cases definition : (Mana.facts spell.card).ability
    case Spell p => exact SharedProgramStable.ordinary decks g rest spell p payload definition top before stable lands combat blockers
    case Damage first second => exact SharedDamageStable.resolves decks g rest spell first second payload definition top before stable lands combat blockers
    all_goals
      apply SharedCreatureCore.ready decks g before rest spell payload top
      · intro a b; simp [definition]
      · intro p; simp [definition]

#print axioms resolves
end SharedResolveCore
