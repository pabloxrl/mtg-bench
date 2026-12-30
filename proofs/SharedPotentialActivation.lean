import SharedPotential
import SharedActivatedExecution
import SharedActivationPrograms
import ActivatedPotentialFrame

open Aeneas Aeneas.Std mtg_engine
namespace SharedPotentialActivation
open SharedPotential ActivatedPotential OpeningTransition OpeningActions InteractionActivation InteractionManaMenu
noncomputable section

theorem stack_count (g : Game) (p : Permanent) (targets : Targets)
    (ability : activated.Ability) (stack : alloc.vec.Vec StackSpell)
    (definition : (Mana.facts p.card).ability = .Activated ability)
    (h : ActivatedExecution.StackResult g p targets ability.effect stack) :
    (stack.val.filter paidEntry).length = (g.stack.val.filter paidEntry).length + ActivatedPotentialFrame.added ability.effect := by
  cases effect : ability.effect with
  | Mana kind amount =>
    simp only [ActivatedExecution.StackResult,effect] at h
    rw [h]; simp [effect,ActivatedPotentialFrame.added]
  | Program program =>
    simp only [ActivatedExecution.StackResult,effect] at h
    simp [h,paidEntry,SharedStackEvents.triggered,definition,effect,ActivatedPotentialFrame.added]

theorem committed (g : Game) (p : Permanent) (index : Usize) (paid : activated.Paid)
    (targets : Targets) (ability : activated.Ability) (stack : alloc.vec.Vec StackSpell)
    (selected : (seat g).board.val[index.val]? = some p)
    (definition : (Mana.facts p.card).ability = .Activated ability)
    (stacked : ActivatedExecution.StackResult g p targets ability.effect stack)
    (spent : credit paid.tapped + total paid.pool + ActivatedPotentialFrame.added ability.effect ≤ credit p.tapped + total (pool g))
    (budget : SharedPotential.Budget g) :
    SharedPotential.Budget {g with
      seats := g.seats.set (actorIndex g.actor)
        {seat g with board := (seat g).board.set index {p with tapped := paid.tapped}}
      mana := g.mana.set (actorIndex g.actor) paid.pool
      stack := stack, priority := {g.priority with passed := false}} := by
  have boards := ActivatedPotentialFrame.board_credit (seat g).board.val index.val p paid.tapped selected
  have counted := stack_count g p targets ability stack definition stacked
  cases actor : g.actor <;>
    simp [SharedPotential.Budget,SharedPotential.potential,SharedPotential.unspent,
      actorIndex,seat,OpeningRound.get,actorFin,actor,Array.set_val_eq,alloc.vec.Vec.set_val_eq,
      pool,TwoDeck.atPlayer,TwoDeck.player] at boards spent budget ⊢
  all_goals omega

@[step] theorem preserves (g : Game) (p : Permanent) (payment : interaction.ManaPool)
    (targets : Targets) (ability : activated.Ability) (source : activated.Source)
    (paid : activated.Paid) (actions : alloc.vec.Vec Action)
    (budget : SharedPotential.Budget g) (events : EventCapacity.Budget g) (tokens : TokenCapacity.Budget g)
    (definition : (Mana.facts p.card).ability = .Activated ability)
    (spent : credit paid.tapped + total paid.pool + ActivatedPotentialFrame.added ability.effect ≤ credit p.tapped + total (pool g))
    (ho : g.outcome = none) (holder : g.priority.holder = g.actor)
    (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.Activate p.id payment targets ∈ actions.val)
    (hb : (seat g).board.length ≤ 240) (member : p ∈ (seat g).board.val)
    (unique : ∀ a ∈ (seat g).board.val, ∀ b ∈ (seat g).board.val, a.id = b.id → a = b)
    (ha : activated.Card.activation p.card = .ok (some ability))
    (hs : Permanent.activation_source p = .ok source)
    (hp : activated.Ability.prepare ability source (pool g) payment = .ok (some paid)) :
    Game.apply g g.actor (.Activate p.id payment targets) ⦃ r =>
      r.1 = .Ok () ∧ SharedPotential.Budget r.2 ⦄ := by
  apply WP.spec_mono (SharedActivatedExecution.activates g p payment targets ability source paid actions
    ho holder hmenu hm hb member unique ha hs hp (SharedPotential.capacity g budget events tokens).2)
  rintro r ⟨ok,index,stack,selected,result,state⟩
  refine ⟨ok,?_⟩
  rw [state]
  exact committed g p index paid targets ability stack selected definition result spent budget

#print axioms committed
#print axioms preserves
end
end SharedPotentialActivation
