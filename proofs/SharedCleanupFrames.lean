import SharedCleanupExecution
import SharedBoardTypeFrames
import SharedStable

open Aeneas Aeneas.Std mtg_engine
namespace SharedCleanupFrames
open InteractionCleanup OpeningTransition

/-- Cleanup's two board traversals preserve every projection unchanged by
clearing damage/temporary effects and by readying next turn's permanents. -/
theorem mapped {α : Type} (g r : Game) (effect : Effect g r)
    (f : Permanent → α) (clear : ∀ p, f (TurnSeats.cleared p) = f p)
    (ready : ∀ p, f (TurnSeats.ready p) = f p) :
    ∀ i : Fin 2, r.seats.val[i.val].board.val.map f = g.seats.val[i.val].board.val.map f := by
  unfold Effect at effect
  split at effect
  · subst r; exact fun _ => rfl
  · obtain ⟨s0,s1,next,turn,h0,h1,hn,ht,rfl⟩ := effect
    have zero := congrArg (List.map f) h0.board
    have one := congrArg (List.map f) h1.board
    have new := congrArg (List.map f) hn.board
    simp only [List.map_map,Function.comp_def,clear,ready] at zero one new
    intro i
    fin_cases i <;> cases active : g.active <;>
      simp [Foundation.other,actorIndex,Array.set_val_eq,TwoDeck.atPlayer,active] at zero one new ⊢
    all_goals first | exact zero | exact one | rw [new,zero] | rw [new,one]

theorem predicates (g r : Game) (effect : Effect g r) (P : Permanent → Prop)
    (clear : ∀ p, P p → P (TurnSeats.cleared p))
    (ready : ∀ p, P p → P (TurnSeats.ready p))
    (before : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, P p) :
    ∀ i : Fin 2, ∀ p ∈ r.seats.val[i.val].board.val, P p := by
  unfold Effect at effect
  split at effect
  · subst r; exact before
  · obtain ⟨s0,s1,next,turn,h0,h1,hn,ht,rfl⟩ := effect
    have zero : ∀ p ∈ s0.board.val, P p := by
      intro p member
      rw [h0.board] at member
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp member
      exact clear q (before 0 q hq)
    have one : ∀ p ∈ s1.board.val, P p := by
      intro p member
      rw [h1.board] at member
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp member
      exact clear q (before 1 q hq)
    have new : ∀ p ∈ next.board.val, P p := by
      intro p member
      rw [hn.board] at member
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp member
      apply ready q
      split at hq <;> first | exact zero q hq | exact one q hq
    intro i
    fin_cases i <;> cases active : g.active <;> simp [Foundation.other,actorIndex,Array.set_val_eq,active]
    all_goals first | exact zero | exact one | exact new

theorem zones (g r : Game) (effect : Effect g r) :
    r.stack = g.stack ∧ r.triggers = g.triggers ∧ r.next_id = g.next_id ∧
      ∀ i : Fin 2, r.seats.val[i.val].hand = g.seats.val[i.val].hand ∧
        r.seats.val[i.val].library = g.seats.val[i.val].library ∧
        r.seats.val[i.val].graveyard = g.seats.val[i.val].graveyard := by
  unfold Effect at effect
  split at effect
  · subst r; exact ⟨rfl,rfl,rfl,fun _ => ⟨rfl,rfl,rfl⟩⟩
  · obtain ⟨s0,s1,next,turn,h0,h1,hn,ht,rfl⟩ := effect
    refine ⟨rfl,rfl,rfl,?_⟩
    intro i
    fin_cases i <;> cases active : g.active <;>
      simp [Foundation.other,actorIndex,Array.set_val_eq,TwoDeck.atPlayer,active,
        hn.hand,hn.library,hn.graveyard,h0.hand,h0.library,h0.graveyard,h1.hand,h1.library,h1.graveyard]

theorem typed (g r : Game) (effect : Effect g r) (before : SharedBoardTypeFrames.Valid g) :
    SharedBoardTypeFrames.Valid r :=
  predicates g r effect _ (by intros; assumption) (by intros; assumption) before

#print axioms mapped
#print axioms predicates
#print axioms zones
#print axioms typed
end SharedCleanupFrames
