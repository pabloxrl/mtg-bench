import TurnPreserve

open Aeneas Aeneas.Std mtg_engine
namespace SpellManaPreservation

/-- Mana activation only changes tapped flags, so all layer and definition
    invariants survive the extracted positional board update. -/
theorem mapped (xs : List Permanent) (ids : List Nat) (f : Permanent → α)
    (tap : ∀ p, f {p with tapped := true} = f p) :
    (Deployment.tapped xs ids).map f = xs.map f := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have bound : i < xs.length := by simpa using hj
    simp only [List.getElem_map,Deployment.tapped_get xs ids i bound]
    split <;> simp [tap]

def activated (g : Game) (n : Nat) : Game :=
  {g with
    seats := g.seats.set (OpeningTransition.actorIndex g.actor)
      (Deployment.tapSeat (InteractionActivation.seat g) [n])}

theorem resources (g : Game) (n : Nat) (h : SpellResource.Budget g) :
    SpellResource.Budget (activated g n) := by
  apply SpellResourceAllocation.statistics_eq g _ h
  · have eq := mapped (InteractionActivation.seat g).board.val [n]
      (fun p => (p.temporary.power.val,p.temporary.toughness.val)) (fun _ => rfl)
    cases a : g.actor <;>
      simp [SpellResource.objects,activated,Deployment.tapSeat,OpeningTransition.actorIndex,
        Array.set_val_eq,InteractionActivation.seat,a,List.map_append,eq] at eq ⊢
    all_goals assumption
  · cases a : g.actor <;>
      simp [SpellResource.graveCredit,activated,Deployment.tapSeat,OpeningTransition.actorIndex,
        Array.set_val_eq,InteractionActivation.seat,a]

theorem permanents (g : Game) (n : Nat) (h : SpellBoardTypes.Valid g) :
    SpellBoardTypes.Valid (activated g n) := by
  apply SpellBoardTypes.cards g _ h
  have eq := mapped (InteractionActivation.seat g).board.val [n] (fun p => p.card.val) (fun _ => rfl)
  intro i
  fin_cases i <;> cases a : g.actor <;>
    simp [activated,Deployment.tapSeat,OpeningTransition.actorIndex,
      Array.set_val_eq,InteractionActivation.seat,a,eq] at eq ⊢
  all_goals simp [eq]

theorem plain (g : Game) (n : Nat) (h : DeploymentPlain.Plain g) :
    DeploymentPlain.Plain (activated g n) := by
  let project (p : Permanent) := (p.token,p.plus_one_counters.val)
  have boards : ∀ i : Fin 2, ((activated g n).seats.val[i.val].board.val.map project) =
      (g.seats.val[i.val].board.val.map project) := by
    have same := mapped (InteractionActivation.seat g).board.val [n] project (fun _ => rfl)
    intro i
    fin_cases i <;> cases a : g.actor <;>
      simp [activated,Deployment.tapSeat,OpeningTransition.actorIndex,
        Array.set_val_eq,InteractionActivation.seat,a] at same ⊢
    all_goals exact same
  constructor <;> intro i p hp
  all_goals
    have present : project p ∈ (g.seats.val[i.val].board.val.map project) := by
      rw [← boards i]; exact List.mem_map.mpr ⟨p,hp,rfl⟩
    obtain ⟨q,hq,same⟩ := List.mem_map.mp present
  · have eq := congrArg Prod.fst same
    change q.token = p.token at eq
    rw [← eq]; exact h.1 i q hq
  · have eq := congrArg Prod.snd same
    change q.plus_one_counters.val = p.plus_one_counters.val at eq
    rw [← eq]; exact h.2 i q hq

end SpellManaPreservation
