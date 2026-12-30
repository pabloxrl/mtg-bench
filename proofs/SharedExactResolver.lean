import SharedExactDamage
import SharedExactCreature
import SharedResolveCore

open Aeneas Aeneas.Std mtg_engine
namespace SharedExactResolver

/-- The selected resolver preserves the actual deck-pair allocation ceiling.
Readiness is derived from the same stable object core as the ordinary resolver;
no resource hypothesis is introduced separately for each instruction. -/
@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (top : g.stack.val = rest.val ++ [spell]) (before : SharedObjectCore.Core decks g)
    (exactBudget : SharedExactAllocation.Budget decks g)
    (stable : SharedStable.Stable g) (lands : SharedStable.LandsZero g)
    (combat : g.combat.length ≤ 240) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => SharedExactAllocation.Budget decks r ⦄ := by
  have registered := (before.payloads spell (by rw [top]; simp)).1
  cases payload : spell.ability with
  | some captured =>
    obtain ⟨id,p⟩ := captured
    exact SharedExactAllocation.ability decks g rest spell p id payload top
      (SharedProgramStable.ability_domain decks g rest spell p id payload top before stable lands combat blockers)
      before.resources.1 exactBudget
  | none =>
    cases definition : (Mana.facts spell.card).ability
    case Spell p =>
      exact SharedExactAllocation.ordinary decks g rest spell p payload registered definition top
        (SharedProgramStable.ordinary_domain decks g rest spell p payload definition top before stable lands combat blockers)
        before.resources.1 exactBudget
    case Damage first second =>
      exact SharedExactDamage.resolves decks g rest spell first second payload registered definition top exactBudget
        (SharedDamageReady.composition decks g rest spell first second payload top before
          (SharedDamageStable.ready decks g spell first second before registered definition stable lands) combat blockers)
    all_goals
      have bounds := SharedRecipeReadiness.deaths decks g before.toRecipe
      refine SharedExactCreature.resolves decks (InteractionStack.popped g rest) spell ?_ ?_ payload registered ?_ ?_ ?_ ?_
      · simp only [SharedExactAllocation.Budget,TokenCapacity.remaining,top,List.map_append,List.sum_append,
          List.map_singleton,List.sum_singleton] at exactBudget
        simp only [InteractionStack.popped,TokenCapacity.remaining]
        omega
      · simp only [SharedExactAllocation.Budget,CounterCapacity.remaining,CounterCapacity.used,top,
          List.map_append,List.sum_append,List.map_singleton,List.sum_singleton] at exactBudget
        simp only [InteractionStack.popped,CounterCapacity.remaining,CounterCapacity.used]
        omega
      · intro a b; simp [definition]
      · intro p; simp [definition]
      · have all : (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.length ≤ 240 := by
          cases spell.controller
          · exact bounds.boards 0
          · exact bounds.boards 1
        have big : 240 < Usize.max := by scalar_tac
        change (TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)).board.length < Usize.max
        omega
      · have room := bounds.room
        change g.triggers.pending.length < Usize.max
        omega

#print axioms resolves
end SharedExactResolver
