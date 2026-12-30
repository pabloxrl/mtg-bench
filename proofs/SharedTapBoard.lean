import ActivatedBoardFrames
import ActivatedInventory
import SharedExactState

open Aeneas Aeneas.Std mtg_engine
namespace SharedTapBoard
open OpeningTransition InteractionActivation

/-- The selected source is required to be the existing object at this index;
paying a tap cost is not an arbitrary replacement of an object. -/
theorem mapped {α : Type} (board : alloc.vec.Vec Permanent) (index : Usize)
    (source : Permanent) (tapped : Bool) (selected : board.val[index.val]? = some source)
    (f : Permanent → α) (stable : ∀ p tapped, f {p with tapped} = f p) :
    (board.set index {source with tapped}).val.map f = board.val.map f := by
  have hn := (List.getElem?_eq_some_iff.mp selected).1
  have he := (List.getElem?_eq_some_iff.mp selected).2
  simp only [alloc.vec.Vec.set_val_eq,List.map_set,stable]
  apply List.ext_getElem
  · simp
  · intro j hj hk
    simp only [List.getElem_set]
    split
    · rename_i eq
      subst j
      simpa only [List.getElem_map] using congrArg f he.symm
    · rfl

def committed (g : Game) (p : Permanent) (index : Usize) (paid : activated.Paid) : Game :=
  {g with
    seats := g.seats.set (actorIndex g.actor)
      {seat g with board := (seat g).board.set index {p with tapped := paid.tapped}}
    mana := g.mana.set (actorIndex g.actor) paid.pool
    priority := {g.priority with passed := false}}

theorem maps {α : Type} (g : Game) (p : Permanent) (index : Usize) (paid : activated.Paid)
    (selected : (seat g).board.val[index.val]? = some p)
    (f : Permanent → α) (stable : ∀ p tapped, f {p with tapped} = f p) :
    ∀ i : Fin 2, ((committed g p index paid).seats.val[i.val].board.val.map f) =
      g.seats.val[i.val].board.val.map f := by
  have same := mapped (seat g).board index p paid.tapped selected f stable
  intro i
  fin_cases i <;> cases actor : g.actor <;>
    simp [committed,actorIndex,seat,Array.set_val_eq,actor] at same ⊢
  all_goals exact same

theorem predicates (g : Game) (p : Permanent) (index : Usize) (paid : activated.Paid)
    (selected : (seat g).board.val[index.val]? = some p)
    (predicate : Permanent → Prop)
    (stable : ∀ q tapped, predicate q → predicate {q with tapped})
    (all : ∀ i : Fin 2, ∀ q ∈ g.seats.val[i.val].board.val, predicate q) :
    ∀ i : Fin 2, ∀ q ∈ (committed g p index paid).seats.val[i.val].board.val, predicate q := by
  exact ActivatedBoardFrames.committed g p index paid g.stack predicate stable all (List.mem_of_getElem? selected)

theorem physical (g : Game) (p : Permanent) (index : Usize) (paid : activated.Paid)
    (selected : (seat g).board.val[index.val]? = some p) (i : Fin 2) :
    (((committed g p index paid).seats.val[i.val].board.val.filter (fun q => q.token.isNone)).map Permanent.card) =
      ((g.seats.val[i.val].board.val.filter (fun q => q.token.isNone)).map Permanent.card) := by
  have same := maps g p index paid selected (fun q => (q.token.isNone,q.card)) (by intros; rfl) i
  have selectedCards := congrArg (fun pairs : List (Bool × cards.Card) => (pairs.filter Prod.fst).map Prod.snd) same
  simpa [List.filter_map,List.map_map,Function.comp_def] using selectedCards

#print axioms mapped
#print axioms physical
end SharedTapBoard
