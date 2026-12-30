import SharedObjectLand
import SharedCreatureState

open Aeneas Aeneas.Std mtg_engine
namespace SharedStateLand
open InteractionActivation

@[step] theorem plays (decks : Player → cards.Deck) (g : Game) (index : Usize)
    (actions : alloc.vec.Vec Action) (before : SharedStateCore.Core decks g)
    (live : g.outcome = none) (holder : g.priority.holder = g.actor)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.PlayLand index ∈ actions.val)
    (handBound : (seat g).hand.length ≤ 40) (inside : index.val < (seat g).hand.length)
    (boardBound : (seat g).board.length ≤ 240)
    (registered : ((seat g).hand.val[index.val]'inside).val < 60) (color : cards.Color)
    (definition : (Mana.facts ((seat g).hand.val[index.val]'inside)).ability = .BasicMana color) :
    Game.apply g g.actor (.PlayLand index) ⦃ r => r.1 = .Ok () ∧ SharedStateCore.Core decks r.2 ⦄ := by
  have identity : g.next_id.val < 255 := by have cap := before.recipe.1; omega
  apply WP.spec_mono (WP.spec_and
    (SharedObjectLand.plays decks g index actions before.toObjects live holder menu legal handBound inside boardBound registered color definition)
    (SharedLand.plays g index actions live holder menu legal handBound inside boardBound identity))
  rintro r ⟨⟨ok,objects⟩,_,remaining,board,next,removed,added,advanced,state⟩
  have good : ∀ p ∈ board.val,
      (SharedStable.land p = true ∨ p.damage.val < (PermanentToughness.effective p).toNat) ∧
      (SharedStable.land p = true → p.damage.val = 0) := by
    intro p member
    rw [added] at member
    rcases List.mem_append.mp member with prior | new
    · cases actor : g.actor
      · exact ⟨before.stable 0 p (by simpa [seat,OpeningTransition.actorIndex,actor] using prior),
          before.lands 0 p (by simpa [seat,OpeningTransition.actorIndex,actor] using prior)⟩
      · exact ⟨before.stable 1 p (by simpa [seat,OpeningTransition.actorIndex,actor] using prior),
          before.lands 1 p (by simpa [seat,OpeningTransition.actorIndex,actor] using prior)⟩
    · rw [List.mem_singleton.mp new]
      refine ⟨SharedCreatureState.catalog _ registered ?_ ?_ g.next_id,fun _ => rfl⟩
      · intro a b
        change (Mana.facts ((seat g).hand.val[index.val]'inside)).ability ≠ .Damage a b
        rw [definition]; simp
      · intro p
        change (Mana.facts ((seat g).hand.val[index.val]'inside)).ability ≠ .Spell p
        rw [definition]; simp
  refine ⟨ok,objects,?_,?_⟩
  all_goals
    rw [state]
    intro i p member
    fin_cases i <;> cases actor : g.actor <;>
      simp [seat,OpeningTransition.actorIndex,Array.set_val_eq,actor] at member ⊢
  all_goals first
    | simpa using (good p member).1
    | simpa using (good p member).2
    | simpa using before.stable 0 p member
    | simpa using before.stable 1 p member
    | simpa using before.lands 0 p member
    | simpa using before.lands 1 p member

#print axioms plays
end SharedStateLand
