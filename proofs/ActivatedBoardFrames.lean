import ActivatedDamageBound

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedBoardFrames
open OpeningTransition OpeningActions InteractionActivation InteractionManaMenu

/-- An activation changes only the source's tapped bit on either battlefield. -/
theorem paid_board (board : alloc.vec.Vec Permanent) (index : Usize) (p : Permanent)
    (tapped : Bool) (predicate : Permanent → Prop)
    (stable : ∀ q tapped, predicate q → predicate {q with tapped})
    (all : ∀ q ∈ board.val, predicate q) (member : p ∈ board.val) :
    ∀ q ∈ (board.set index {p with tapped}).val, predicate q := by
  intro q hq
  simp only [alloc.vec.Vec.set_val_eq] at hq
  rcases List.mem_or_eq_of_mem_set hq with old | changed
  · exact all q old
  · rw [changed]; exact stable p tapped (all p member)

theorem committed (g : Game) (p : Permanent) (index : Usize) (paid : activated.Paid)
    (stack : alloc.vec.Vec StackSpell) (predicate : Permanent → Prop)
    (stable : ∀ q tapped, predicate q → predicate {q with tapped})
    (all : ∀ i : Fin 2, ∀ q ∈ g.seats.val[i.val].board.val, predicate q)
    (member : p ∈ (seat g).board.val) :
    ∀ i : Fin 2, ∀ q ∈ ({g with
      seats := g.seats.set (actorIndex g.actor)
        {seat g with board := (seat g).board.set index {p with tapped := paid.tapped}}
      mana := g.mana.set (actorIndex g.actor) paid.pool
      stack := stack, priority := {g.priority with passed := false}} : Game).seats.val[i.val].board.val,
      predicate q := by
  have here : ∀ q ∈ (seat g).board.val, predicate q := by
    cases ha : g.actor <;> simpa [seat,actorIndex,OpeningRound.get,actorFin,ha] using all (actorFin g.actor)
  have modified := paid_board (seat g).board index p paid.tapped predicate stable here member
  intro i
  fin_cases i <;> cases ha : g.actor <;>
    simp [actorIndex,seat,OpeningRound.get,actorFin,ha,Array.set_val_eq] at modified ⊢
  all_goals first | exact modified | exact all 0 | exact all 1

@[step] theorem preserves (g : Game) (p : Permanent) (payment : interaction.ManaPool)
    (targets : Targets) (ability : activated.Ability) (source : activated.Source)
    (paid : activated.Paid) (actions : alloc.vec.Vec Action)
    (predicate : Permanent → Prop)
    (stable : ∀ p tapped, predicate p → predicate {p with tapped})
    (boards : ∀ i : Fin 2, ∀ q ∈ g.seats.val[i.val].board.val, predicate q)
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
      r.1 = .Ok () ∧ (∀ i : Fin 2, ∀ q ∈ r.2.seats.val[i.val].board.val, predicate q) ⦄ := by
  apply WP.spec_mono (ActivatedExecution.activates g p payment targets ability source paid actions
    ho holder hmenu hm hb member unique ha hs hp capacity)
  intro r hr
  obtain ⟨ok,index,stack,selected,result,state⟩ := hr
  refine ⟨ok,?_⟩
  rw [state]
  exact committed g p index paid stack predicate stable boards member

def Bounds (p : Permanent) : Prop :=
  SpellTemporaryBounds.Stats 320 p ∧ p.damage.val ≤ 327 ∧
    (SpellTargets.land (Mana.facts p.card).card_type = true → p.damage.val = 0)

def Bounded (g : Game) : Prop :=
  ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, Bounds p

theorem bounds_stable (p : Permanent) (tapped : Bool) (h : Bounds p) :
    Bounds {p with tapped} := h

theorem components (g : Game) (h : Bounded g) :
    SpellTemporaryBounds.Bounded 320 g ∧ ActivatedDamageBound.Room g ∧ ActivatedDamageBound.LandsZero g :=
  ⟨fun i p hp => (h i p hp).1,fun i p hp => (h i p hp).2.1,fun i p hp => (h i p hp).2.2⟩

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Bounded g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  intro g h i p hp
  have empty : g.seats.val[i.val].board.val = [] := (h.seats i).board
  rw [empty] at hp
  contradiction

#print axioms initialized
#print axioms components
#print axioms paid_board
#print axioms committed
#print axioms preserves
end ActivatedBoardFrames
