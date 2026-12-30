import SharedRecipeCore
import SharedRecipeCasting
import EventCreditCasting
import SharedPayload

open Aeneas Aeneas.Std mtg_engine
namespace SharedRecipeCastCore
open OpeningTransition

theorem inventory (g : Game) (hand : Usize) (targets : Targets)
    (hi : hand.val < (InteractionActivation.seat g).hand.length)
    (remaining : alloc.vec.Vec cards.Card) (stack : alloc.vec.Vec StackSpell)
    (hremaining : remaining.val = (InteractionActivation.seat g).hand.val.eraseIdx hand.val)
    (hstack : stack.val = g.stack.val ++ [{ability := none, card := (InteractionActivation.seat g).hand.val[hand.val]'hi, controller := g.actor, targets := targets}])
    (next : interaction.ManaPool) (p : Player) :
    (SharedInventory.inventory {g with seats := g.seats.set (actorIndex g.actor) {InteractionActivation.seat g with hand := remaining}, mana := g.mana.set (actorIndex g.actor) next, stack := stack, priority := {g.priority with passed := false}} p).Perm
      (SharedInventory.inventory g p) := by
  have moved := InteractionInventory.move_to_tail (InteractionActivation.seat g).hand.val
    ((InteractionActivation.seat g).library.val ++ (InteractionActivation.seat g).graveyard.val ++
      ((InteractionActivation.seat g).board.val.filter (fun p => p.token.isNone)).map Permanent.card ++ ActivatedInventory.stackCards g.stack.val g.actor) hand.val hi
  cases ha : g.actor <;> cases hp : p
  all_goals
    simp [SharedInventory.inventory, SpellDestroy.seatInventory, ActivatedInventory.stackCards, hstack, hremaining, ha, hp,
      actorIndex, InteractionActivation.seat, TwoDeck.atPlayer, TwoDeck.player,
      Array.set_val_eq, List.append_assoc] at moved ⊢
  all_goals exact moved

theorem committed (decks : Player → cards.Deck) (g : Game) (hand : Usize) (targets : Targets)
    (inside : hand.val < (InteractionActivation.seat g).hand.length)
    (remaining : alloc.vec.Vec cards.Card) (stack : alloc.vec.Vec StackSpell)
    (removed : remaining.val = (InteractionActivation.seat g).hand.val.eraseIdx hand.val)
    (pushed : stack.val = g.stack.val ++
      [{ability := none,card := (InteractionActivation.seat g).hand.val[hand.val]'inside,
        controller := g.actor,targets := targets}])
    (pool : interaction.ManaPool) (before : SharedRecipeCore.Core decks g) :
    SharedRecipeCore.Core decks {g with
      seats := g.seats.set (actorIndex g.actor) {InteractionActivation.seat g with hand := remaining}
      mana := g.mana.set (actorIndex g.actor) pool
      stack := stack
      priority := {g.priority with passed := false}} := by
  have recipe := SharedRecipeCasting.committed g hand targets inside remaining stack removed pushed pool before.recipe
  have events := EventCreditCasting.committed g hand targets inside remaining stack removed pushed pool before.events
  have conserved := fun player => (inventory g hand targets inside remaining stack removed pushed pool player).trans (before.inventory player)
  refine ⟨⟨conserved,⟨?_,?_,?_⟩,events,?_⟩,recipe,?_⟩
  · constructor
    · cases actor : g.actor <;>
        simpa [InteractionIdentity.ids,InteractionActivation.seat,actorIndex,Array.set_val_eq,actor]
          using before.resources.1.below
    · cases actor : g.actor <;>
        simpa [InteractionIdentity.ids,InteractionActivation.seat,actorIndex,Array.set_val_eq,actor]
          using before.resources.1.unique
  · unfold TokenCapacity.Budget
    have bound := recipe.1
    omega
  · unfold CounterCapacity.Budget
    have bound := recipe.2
    omega
  · intro i
    fin_cases i <;> cases actor : g.actor <;>
      simp [InteractionActivation.seat,actorIndex,Array.set_val_eq,actor]
    all_goals first | exact before.board 0 | exact before.board 1
  · constructor
    · cases actor : g.actor <;>
        simpa [SpellResource.objects,InteractionActivation.seat,actorIndex,Array.set_val_eq,actor]
          using before.temporary.nonnegative
    · cases actor : g.actor <;>
        simpa [SpellResource.objects,SpellResource.power,SpellResource.graveCredit,
          InteractionActivation.seat,actorIndex,Array.set_val_eq,actor] using before.temporary.power
    · cases actor : g.actor <;>
        simpa [SpellResource.objects,SpellResource.toughness,SpellResource.graveCredit,
          InteractionActivation.seat,actorIndex,Array.set_val_eq,actor] using before.temporary.toughness

@[step] theorem targeted (decks : Player → cards.Deck) (g : Game) (hand : Usize) (payment next : interaction.ManaPool)
    (targets : Targets) (actions : alloc.vec.Vec Action) (before : SharedRecipeCore.Core decks g)
    (live : g.outcome = none) (holder : g.priority.holder = g.actor)
    (menu : Game.legal_actions g = .ok actions)
    (legal : Action.CastTargeted hand payment targets ∈ actions.val)
    (handBound : (InteractionActivation.seat g).hand.length ≤ 40)
    (inside : hand.val < (InteractionActivation.seat g).hand.length)
    (cardBound : ((InteractionActivation.seat g).hand.val[hand.val]'inside).val < 60)
    (stackBound : g.stack.length < Usize.max)
    (paid : interaction.ManaPool.pay (InteractionActivation.pool g)
      (Mana.facts ((InteractionActivation.seat g).hand.val[hand.val]'inside)).cost payment = .ok (some next)) :
    Game.apply g g.actor (.CastTargeted hand payment targets) ⦃ r =>
      r.1 = .Ok () ∧ SharedRecipeCore.Core decks r.2 ⦄ := by
  apply WP.spec_mono (InteractionCasting.targeted_cast_with_room g hand payment next targets actions
    live holder menu legal handBound inside cardBound stackBound paid)
  rintro r ⟨ok,remaining,stack,removed,pushed,result⟩
  refine ⟨ok,?_⟩
  rw [result]
  exact committed decks g hand targets inside remaining stack removed pushed next before

@[step] theorem paid (decks : Player → cards.Deck) (g : Game) (hand : Usize) (payment next : interaction.ManaPool)
    (actions : alloc.vec.Vec Action) (before : SharedRecipeCore.Core decks g)
    (live : g.outcome = none) (holder : g.priority.holder = g.actor)
    (menu : Game.legal_actions g = .ok actions)
    (legal : Action.CastPaid hand payment ∈ actions.val)
    (handBound : (InteractionActivation.seat g).hand.length ≤ 40)
    (inside : hand.val < (InteractionActivation.seat g).hand.length)
    (cardBound : ((InteractionActivation.seat g).hand.val[hand.val]'inside).val < 60)
    (stackBound : g.stack.length < Usize.max)
    (paid : interaction.ManaPool.pay (InteractionActivation.pool g)
      (Mana.facts ((InteractionActivation.seat g).hand.val[hand.val]'inside)).cost payment = .ok (some next)) :
    Game.apply g g.actor (.CastPaid hand payment) ⦃ r =>
      r.1 = .Ok () ∧ SharedRecipeCore.Core decks r.2 ⦄ := by
  apply WP.spec_mono (InteractionCasting.creature_cast_with_room g hand payment next actions
    live holder menu legal handBound inside cardBound stackBound paid)
  rintro r ⟨ok,remaining,stack,removed,pushed,result⟩
  refine ⟨ok,?_⟩
  rw [result]
  exact committed decks g hand .None inside remaining stack removed pushed next before

#print axioms committed
#print axioms targeted
#print axioms paid
end SharedRecipeCastCore
