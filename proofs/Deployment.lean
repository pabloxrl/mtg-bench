import Mana
import OpeningAPI
import InteractionActivation

open Aeneas Aeneas.Std mtg_engine

namespace Deployment

/-- Only the tapped flag of selected positions changes. -/
def tapped (board : List Permanent) (payment : List Nat) : List Permanent :=
  board.mapIdx (fun i p => if i ∈ payment then { p with tapped := true } else p)

@[simp] theorem tapped_length (board : List Permanent) (payment : List Nat) :
    (tapped board payment).length = board.length := by simp [tapped]

@[simp] theorem tapped_nil (board : List Permanent) : tapped board [] = board := by
  apply List.ext_getElem <;> simp [tapped]

theorem tapped_get (board : List Permanent) (payment : List Nat) (i : Nat)
    (hi : i < board.length) :
    (tapped board payment)[i]'(by simpa using hi) =
      if i ∈ payment then { board[i] with tapped := true } else board[i] := by
  simp [tapped]

theorem tapped_push (board : List Permanent) (payment : List Nat) (i : Nat)
    (hi : i < board.length) :
    (tapped board payment).set i { (tapped board payment)[i]'(by simpa using hi) with tapped := true } =
      tapped board (payment ++ [i]) := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    by_cases hj : j = i
    · subst j
      simp [List.getElem_set, tapped_get, hi]
      split <;> simp
    · have hlt : j < board.length := by simpa using h2
      simp [List.getElem_set, tapped_get, hlt, hj]

def tapSeat (s : Seat) (payment : List Nat) : Seat :=
  { s with board := alloc.vec.Vec.from (tapped s.board.val payment) (by simpa using s.board.property) }

theorem tapSeat_step (s : Seat) (prior : List Nat) (i : Usize)
    (hi : i.val < s.board.length) :
    let cur := tapSeat s prior
    let p := cur.board.val[i.val]'(by simpa [cur, tapSeat] using hi)
    { cur with board := cur.board.set i { p with tapped := true } } =
      tapSeat s (prior ++ [i.val]) := by
  dsimp only [tapSeat]
  congr 1
  apply (alloc.vec.Vec.eq_iff _ _).mpr
  simp only [alloc.vec.Vec.set_val_eq, alloc.vec.Vec.from_val]
  exact tapped_push s.board.val prior i.val hi

/-- Activating one selected mana source has an immediate full-state effect:
    tap that source, credit its pool, retain the stack and holder, clear passes. -/
@[step] theorem activate_mana_refines (g : Game) (id : U8) (actions : alloc.vec.Vec Action)
    (live : g.outcome = none) (holder : g.priority.holder = g.actor)
    (menu : Game.legal_actions g = .ok actions)
    (member : Action.ActivateMana id ∈ actions.val)
    (bound : (InteractionActivation.seat g).board.length ≤ 40)
    (cards : ∀ p ∈ (InteractionActivation.seat g).board.val, p.card.val < 52)
    (unique : ∀ p ∈ (InteractionActivation.seat g).board.val,
      ∀ q ∈ (InteractionActivation.seat g).board.val, p.id = q.id → p = q)
    (source : Action.ActivateMana id ∈ InteractionManaMenu.menu (InteractionActivation.pool g)
      (InteractionActivation.seat g).board.val) :
    Game.apply g g.actor (.ActivateMana id) ⦃ r => r.1 = .Ok () ∧ ∃ (n : Usize) (p : Permanent) (next : interaction.ManaPool),
      (InteractionActivation.seat g).board.val[n.val]? = some p ∧ p.id = id ∧
      InteractionMana.amounts next = (InteractionMana.amounts (InteractionActivation.pool g)).set
        (InteractionManaMenu.kind p.card).val
        ((InteractionMana.amounts (InteractionActivation.pool g))[(InteractionManaMenu.kind p.card).val]! + 1) ∧
      r.2 = {g with
        seats := g.seats.set (OpeningTransition.actorIndex g.actor)
          (tapSeat (InteractionActivation.seat g) [n.val]),
        mana := g.mana.set (OpeningTransition.actorIndex g.actor) next,
        priority := {g.priority with passed := false}} ⦄ := by
  apply WP.spec_mono (InteractionActivation.activates_catalog g id actions live holder menu member bound cards unique source)
  rintro ⟨result,r⟩ ⟨ok,n,p,next,lookup,identity,pool,frame⟩
  refine ⟨ok,n,p,next,lookup,identity,pool,?_⟩
  obtain ⟨index,value⟩ := List.getElem?_eq_some_iff.mp lookup
  have board : (InteractionActivation.seat g).board.set n {p with tapped := true} =
      (tapSeat (InteractionActivation.seat g) [n.val]).board := by
    apply (alloc.vec.Vec.eq_iff _ _).mpr
    simp only [alloc.vec.Vec.set_val_eq, tapSeat, alloc.vec.Vec.from_val]
    have step := tapped_push (InteractionActivation.seat g).board.val [] n.val index
    simpa only [tapped_nil, value, List.nil_append] using step
  rw [frame, board]
  rfl

end Deployment
