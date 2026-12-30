import SharedRecipeCastCore
import SharedObjectCore

open Aeneas Aeneas.Std mtg_engine
namespace SharedObjectCasting
open OpeningTransition

theorem committed (decks : Player → cards.Deck) (g : Game) (hand : Usize) (targets : Targets)
    (inside : hand.val < (InteractionActivation.seat g).hand.length)
    (remaining : alloc.vec.Vec cards.Card) (stack : alloc.vec.Vec StackSpell)
    (removed : remaining.val = (InteractionActivation.seat g).hand.val.eraseIdx hand.val)
    (pushed : stack.val = g.stack.val ++
      [{ability := none,card := (InteractionActivation.seat g).hand.val[hand.val]'inside,
        controller := g.actor,targets := targets}])
    (pool : interaction.ManaPool) (before : SharedObjectCore.Core decks g) :
    SharedObjectCore.Core decks {g with
      seats := g.seats.set (actorIndex g.actor) {InteractionActivation.seat g with hand := remaining}
      mana := g.mana.set (actorIndex g.actor) pool
      stack := stack
      priority := {g.priority with passed := false}} := by
  refine ⟨⟨SharedRecipeCastCore.committed decks g hand targets inside remaining stack removed pushed pool before.toRecipe,
    before.pending,?_⟩,?_⟩
  · rw [pushed]
    exact SharedPayload.append _ _ before.payloads (SharedPayload.ordinary _
      (SharedInventory.supported decks g before.inventory g.actor _ (by
        simp only [SharedInventory.inventory,SpellDestroy.seatInventory,List.mem_append]
        have same : InteractionActivation.seat g = TwoDeck.atPlayer g.seats (TwoDeck.player g.actor) := by cases actor : g.actor <;> simp [InteractionActivation.seat,actorIndex,TwoDeck.atPlayer,TwoDeck.player,actor]
        rw [← same]
        exact Or.inl (Or.inl (Or.inl (Or.inl (List.getElem_mem _)))))) rfl)
  · apply TokenOriginFrames.boards_eq g _ before.origins
    intro i
    fin_cases i <;> cases actor : g.actor <;>
      simp [InteractionActivation.seat,actorIndex,Array.set_val_eq,actor]

@[step] theorem targeted (decks : Player → cards.Deck) (g : Game) (hand : Usize) (payment next : interaction.ManaPool)
    (targets : Targets) (actions : alloc.vec.Vec Action) (before : SharedObjectCore.Core decks g)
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
      r.1 = .Ok () ∧ SharedObjectCore.Core decks r.2 ⦄ := by
  apply WP.spec_mono (InteractionCasting.targeted_cast_with_room g hand payment next targets actions
    live holder menu legal handBound inside cardBound stackBound paid)
  rintro r ⟨ok,remaining,stack,removed,pushed,result⟩
  refine ⟨ok,?_⟩
  rw [result]
  exact committed decks g hand targets inside remaining stack removed pushed next before

@[step] theorem paid (decks : Player → cards.Deck) (g : Game) (hand : Usize) (payment next : interaction.ManaPool)
    (actions : alloc.vec.Vec Action) (before : SharedObjectCore.Core decks g)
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
      r.1 = .Ok () ∧ SharedObjectCore.Core decks r.2 ⦄ := by
  apply WP.spec_mono (InteractionCasting.creature_cast_with_room g hand payment next actions
    live holder menu legal handBound inside cardBound stackBound paid)
  rintro r ⟨ok,remaining,stack,removed,pushed,result⟩
  refine ⟨ok,?_⟩
  rw [result]
  exact committed decks g hand .None inside remaining stack removed pushed next before

#print axioms committed
#print axioms targeted
#print axioms paid
end SharedObjectCasting
