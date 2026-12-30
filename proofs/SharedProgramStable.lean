import SharedProgramCatalog
import SharedObjectCore

open Aeneas Aeneas.Std mtg_engine
namespace SharedProgramStable

/-- The selected ordinary registry discharges instruction and cleanup domains
from the initialized shared core plus stable decision-state conditions. -/
theorem ordinary_domain (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (p : spells.Program)
    (payload : spell.ability = none) (definition : (Mana.facts spell.card).ability = .Spell p)
    (top : g.stack.val = rest.val ++ [spell]) (before : SharedObjectCore.Core decks g)
    (stable : SharedStable.Stable g) (lands : SharedStable.LandsZero g)
    (combat : g.combat.length ≤ 240) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) :
    SharedOrdinaryPost.Composition (InteractionStack.popped g rest) spell p := by
  have registered := (before.payloads spell (by rw [top]; simp)).1
  have simple := SharedProgramCatalog.catalog spell.card registered p (Or.inl definition)
  have safe := (SharedTemporaryProgram.ordinary_catalog spell.card registered p definition).1
  have fragment := SharedFragmentCore.ordinary decks g rest spell p payload definition registered top before.toRecipe
  have marks := SharedStable.marks decks g before.toRecipe stable lands
  apply SharedFragmentProgram.ordinary spell p fragment safe registered
    (SharedProgramCatalog.damage spell p fragment simple marks) _ combat blockers
  intro middle failedHead effect instruction tail
  rw [simple.1] at tail
  contradiction

theorem ability_domain (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (p : spells.Program) (id : U8)
    (payload : spell.ability = some (id,p)) (top : g.stack.val = rest.val ++ [spell])
    (before : SharedObjectCore.Core decks g) (stable : SharedStable.Stable g) (lands : SharedStable.LandsZero g)
    (combat : g.combat.length ≤ 240) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) :
    SharedAbilityPost.Composition (InteractionStack.popped g rest) spell p := by
  have object := before.payloads spell (by rw [top]; simp)
  have source := object.2 id p payload
  have simple := SharedProgramCatalog.catalog spell.card object.1 p (Or.inr source)
  have safe := SharedSourcePrograms.ability_safe spell.card object.1 p source
  have fragment := SharedFragmentCore.ability decks g rest spell p id payload top before.toRecipe safe.2
  have marks := SharedStable.marks decks g before.toRecipe stable lands
  apply SharedFragmentProgram.ability (fun _ => []) spell p fragment safe.1 object.1
    (SharedProgramCatalog.damage spell p fragment simple marks) _ combat blockers
  intro middle failedHead effect instruction tail
  rw [simple.1] at tail
  contradiction

@[step] theorem ordinary (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (p : spells.Program)
    (payload : spell.ability = none) (definition : (Mana.facts spell.card).ability = .Spell p)
    (top : g.stack.val = rest.val ++ [spell]) (before : SharedObjectCore.Core decks g)
    (stable : SharedStable.Stable g) (lands : SharedStable.LandsZero g)
    (combat : g.combat.length ≤ 240) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => SharedObjectCore.Core decks r ⦄ := by
  exact SharedObjectCore.ordinary decks g rest spell p payload definition top before
    (ordinary_domain decks g rest spell p payload definition top before stable lands combat blockers)

/-- Captured trigger/activated payloads derive their actual program and safety
from source provenance, without requiring the source to remain on the board. -/
@[step] theorem ability (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (p : spells.Program) (id : U8)
    (payload : spell.ability = some (id,p)) (top : g.stack.val = rest.val ++ [spell])
    (before : SharedObjectCore.Core decks g) (stable : SharedStable.Stable g) (lands : SharedStable.LandsZero g)
    (combat : g.combat.length ≤ 240) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => SharedObjectCore.Core decks r ⦄ := by
  exact SharedObjectCore.ability decks g rest spell p id payload top before
    (ability_domain decks g rest spell p id payload top before stable lands combat blockers)

#print axioms ordinary
#print axioms ability
end SharedProgramStable
