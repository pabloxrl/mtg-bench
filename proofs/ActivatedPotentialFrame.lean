import ActivatedPotentialCosts

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedPotentialFrame
open ActivatedPotential OpeningTransition OpeningActions InteractionActivation InteractionManaMenu

def added : activated.Effect → Nat
  | .Mana _ _ => 0
  | .Program _ => 1

theorem board_credit (board : List Permanent) (index : Nat) (p : Permanent) (tapped : Bool)
    (selected : board[index]? = some p) :
    ((board.set index {p with tapped}).map (fun q => credit q.tapped)).sum + credit p.tapped =
      (board.map (fun q => credit q.tapped)).sum + credit tapped := by
  induction board generalizing index with
  | nil => simp at selected
  | cons q rest ih =>
    cases index with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at selected
      subst q
      simp
      omega
    | succ index =>
      simp only [List.getElem?_cons_succ] at selected
      have equal := ih index selected
      simp only [List.set_cons_succ,List.map_cons,List.sum_cons]
      omega

theorem stack_length (g : Game) (p : Permanent) (targets : Targets) (effect : activated.Effect)
    (stack : alloc.vec.Vec StackSpell) (h : ActivatedExecution.StackResult g p targets effect stack) :
    stack.length = g.stack.length + added effect := by
  cases effect with
  | Mana kind amount => simp only [ActivatedExecution.StackResult] at h; rw [h]; rfl
  | Program program =>
    simp only [ActivatedExecution.StackResult] at h
    simp [alloc.vec.Vec.length,h,added]

theorem committed (g : Game) (p : Permanent) (index : Usize) (paid : activated.Paid)
    (targets : Targets) (effect : activated.Effect) (stack : alloc.vec.Vec StackSpell)
    (selected : (seat g).board.val[index.val]? = some p)
    (stacked : ActivatedExecution.StackResult g p targets effect stack)
    (spent : credit paid.tapped + total paid.pool + added effect ≤ credit p.tapped + total (pool g))
    (budget : Budget g) :
    Budget {g with
      seats := g.seats.set (actorIndex g.actor)
        {seat g with board := (seat g).board.set index {p with tapped := paid.tapped}}
      mana := g.mana.set (actorIndex g.actor) paid.pool
      stack := stack, priority := {g.priority with passed := false}} := by
  have boards := board_credit (seat g).board.val index.val p paid.tapped selected
  have stackBound := stack_length g p targets effect stack stacked
  change stack.val.length = g.stack.val.length + added effect at stackBound
  cases actor : g.actor <;>
    simp [Budget,potential,unspent,actorIndex,seat,OpeningRound.get,actorFin,
      actor,Array.set_val_eq,alloc.vec.Vec.set_val_eq,pool,TwoDeck.atPlayer,TwoDeck.player] at boards spent budget ⊢
  all_goals omega

@[step] theorem preserves (g : Game) (p : Permanent) (payment : interaction.ManaPool)
    (targets : Targets) (ability : activated.Ability) (source : activated.Source)
    (paid : activated.Paid) (actions : alloc.vec.Vec Action)
    (budget : Budget g)
    (spent : credit paid.tapped + total paid.pool + added ability.effect ≤ credit p.tapped + total (pool g))
    (ho : g.outcome = none) (holder : g.priority.holder = g.actor)
    (hmenu : Game.legal_actions g = .ok actions)
    (hm : Action.Activate p.id payment targets ∈ actions.val)
    (hb : (seat g).board.length ≤ 40) (member : p ∈ (seat g).board.val)
    (unique : ∀ a ∈ (seat g).board.val, ∀ b ∈ (seat g).board.val, a.id = b.id → a = b)
    (ha : activated.Card.activation p.card = .ok (some ability))
    (hs : Permanent.activation_source p = .ok source)
    (hp : activated.Ability.prepare ability source (pool g) payment = .ok (some paid))
    (capacity : g.stack.length < Usize.max) :
    Game.apply g g.actor (.Activate p.id payment targets) ⦃ r =>
      r.1 = .Ok () ∧ Budget r.2 ⦄ := by
  apply WP.spec_mono (ActivatedExecution.activates g p payment targets ability source paid actions
    ho holder hmenu hm hb member unique ha hs hp capacity)
  intro r hr
  obtain ⟨ok,index,stack,selected,result,state⟩ := hr
  refine ⟨ok,?_⟩
  rw [state]
  exact committed g p index paid targets ability.effect stack selected result spent budget

#print axioms preserves
#print axioms board_credit
#print axioms stack_length
#print axioms committed
end ActivatedPotentialFrame
