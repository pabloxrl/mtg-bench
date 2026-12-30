import SharedExactAllocation
import CounterCreditCreature
import InteractionCasting

open Aeneas Aeneas.Std mtg_engine
namespace SharedExactCasting
open OpeningTransition OpeningActions

/-- Announcing a physical spell transfers, rather than duplicates, its future
allocation and counter credits from the hand to the stack. -/
theorem committed (decks : Player → cards.Deck) (g : Game) (hand : Usize) (targets : Targets)
    (inside : hand.val < (InteractionActivation.seat g).hand.length)
    (remaining : alloc.vec.Vec cards.Card) (stack : alloc.vec.Vec StackSpell)
    (removed : remaining.val = (InteractionActivation.seat g).hand.val.eraseIdx hand.val)
    (pushed : stack.val = g.stack.val ++
      [{ability := none,card := (InteractionActivation.seat g).hand.val[hand.val]'inside,
        controller := g.actor,targets := targets}])
    (pool : interaction.ManaPool) (budget : SharedExactAllocation.Budget decks g) :
    SharedExactAllocation.Budget decks {g with
      seats := g.seats.set (actorIndex g.actor) {InteractionActivation.seat g with hand := remaining}
      mana := g.mana.set (actorIndex g.actor) pool
      stack := stack
      priority := {g.priority with passed := false}} := by
  have tokens := ((List.getElem_cons_eraseIdx_perm inside).map TokenCapacity.card).sum_eq
  have counters := ((List.getElem_cons_eraseIdx_perm inside).map CounterCapacity.card).sum_eq
  simp only [List.map_cons,List.sum_cons,← removed] at tokens counters
  have allocated : (stack.val.map TokenCapacity.stack).sum =
      (g.stack.val.map TokenCapacity.stack).sum +
        TokenCapacity.card ((InteractionActivation.seat g).hand.val[hand.val]'inside) := by
    simp [pushed,TokenCapacity.stack]
  have added : (stack.val.map CounterCapacity.stack).sum =
      (g.stack.val.map CounterCapacity.stack).sum +
        CounterCapacity.card ((InteractionActivation.seat g).hand.val[hand.val]'inside) := by
    simp [pushed,CounterCapacity.stack]
  cases actor : g.actor <;>
    simp [SharedExactAllocation.Budget,TokenCapacity.remaining,TokenCapacity.seat,
      CounterCapacity.used,CounterCapacity.remaining,CounterCapacity.seat,
      actorIndex,InteractionActivation.seat,Array.set_val_eq,actor] at tokens counters budget allocated added ⊢
  all_goals rw [allocated,added]; constructor <;> omega

@[step] theorem targeted (decks : Player → cards.Deck) (g : Game) (hand : Usize) (payment next : interaction.ManaPool)
    (targets : Targets) (actions : alloc.vec.Vec Action) (budget : SharedExactAllocation.Budget decks g)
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
      r.1 = .Ok () ∧ SharedExactAllocation.Budget decks r.2 ⦄ := by
  apply WP.spec_mono (InteractionCasting.targeted_cast_with_room g hand payment next targets actions
    live holder menu legal handBound inside cardBound stackBound paid)
  rintro r ⟨ok,remaining,stack,removed,pushed,result⟩
  refine ⟨ok,?_⟩
  rw [result]
  exact committed decks g hand targets inside remaining stack removed pushed next budget

@[step] theorem paid (decks : Player → cards.Deck) (g : Game) (hand : Usize) (payment next : interaction.ManaPool)
    (actions : alloc.vec.Vec Action) (budget : SharedExactAllocation.Budget decks g)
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
      r.1 = .Ok () ∧ SharedExactAllocation.Budget decks r.2 ⦄ := by
  apply WP.spec_mono (InteractionCasting.creature_cast_with_room g hand payment next actions
    live holder menu legal handBound inside cardBound stackBound paid)
  rintro r ⟨ok,remaining,stack,removed,pushed,result⟩
  refine ⟨ok,?_⟩
  rw [result]
  exact committed decks g hand .None inside remaining stack removed pushed next budget

#print axioms committed
#print axioms targeted
#print axioms paid
end SharedExactCasting
