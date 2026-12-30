import SharedPotential
import InteractionCasting

open Aeneas Aeneas.Std mtg_engine
namespace SharedPotentialCasting
open OpeningTransition InteractionActivation
noncomputable section

theorem committed (g : Game) (hand : Usize) (targets : Targets)
    (inside : hand.val < (seat g).hand.length)
    (remaining : alloc.vec.Vec cards.Card) (stack : alloc.vec.Vec StackSpell)
    (removed : remaining.val = (seat g).hand.val.eraseIdx hand.val)
    (pushed : stack.val = g.stack.val ++
      [{ability := none,card := (seat g).hand.val[hand.val]'inside,controller := g.actor,targets := targets}])
    (payment next : interaction.ManaPool)
    (paid : interaction.ManaPool.pay (pool g) (Mana.facts ((seat g).hand.val[hand.val]'inside)).cost payment = .ok (some next))
    (budget : SharedPotential.Budget g) :
    SharedPotential.Budget {g with
      seats := g.seats.set (actorIndex g.actor) {seat g with hand := remaining}
      mana := g.mana.set (actorIndex g.actor) next
      stack := stack
      priority := {g.priority with passed := false}} := by
  have spent := ActivatedPotential.payment_total (pool g) payment next _ paid
  have count := congrArg List.length removed
  simp only [List.length_eraseIdx] at count
  have index : hand.val < (seat g).hand.val.length := inside
  rw [if_pos index] at count
  have stacked : (stack.val.filter SharedPotential.paidEntry).length =
      (g.stack.val.filter SharedPotential.paidEntry).length + 1 := by
    simp [pushed,SharedPotential.paidEntry]
  cases actor : g.actor <;>
    simp [SharedPotential.Budget,SharedPotential.potential,SharedPotential.unspent,
      actorIndex,seat,actor,Array.set_val_eq,pool,TwoDeck.atPlayer,TwoDeck.player,
      alloc.vec.Vec.length] at budget count spent index ⊢
  all_goals omega

@[step] theorem targeted (g : Game) (hand : Usize) (payment next : interaction.ManaPool)
    (targets : Targets) (actions : alloc.vec.Vec Action) (budget : SharedPotential.Budget g)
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
      r.1 = .Ok () ∧ SharedPotential.Budget r.2 ⦄ := by
  apply WP.spec_mono (InteractionCasting.targeted_cast_with_room g hand payment next targets actions
    live holder menu legal handBound inside cardBound stackBound paid)
  rintro r ⟨ok,remaining,stack,removed,pushed,result⟩
  refine ⟨ok,?_⟩
  rw [result]
  exact committed g hand targets inside remaining stack removed pushed payment next paid budget

@[step] theorem paid (g : Game) (hand : Usize) (payment next : interaction.ManaPool)
    (actions : alloc.vec.Vec Action) (budget : SharedPotential.Budget g)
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
      r.1 = .Ok () ∧ SharedPotential.Budget r.2 ⦄ := by
  apply WP.spec_mono (InteractionCasting.creature_cast_with_room g hand payment next actions
    live holder menu legal handBound inside cardBound stackBound paid)
  rintro r ⟨ok,remaining,stack,removed,pushed,result⟩
  refine ⟨ok,?_⟩
  rw [result]
  exact committed g hand .None inside remaining stack removed pushed payment next paid budget

#print axioms committed
#print axioms targeted
#print axioms paid
end
end SharedPotentialCasting
