import ManaAbilityTrace
import InteractionResourceResolution

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedManaEvents
open InteractionActivation InteractionMana InteractionResources ManaGame

def amount : activated.Effect → Nat
  | .Mana _ n => n.val
  | .Program _ => 0

noncomputable def produced (g : Game) (id : U8) : Nat :=
  match (InteractionActivation.seat g).board.val.find? (fun p => p.id == id) with
  | none => 0
  | some p => match (Mana.facts p.card).ability with
    | .Activated ability => amount ability.effect
    | _ => 0

noncomputable def events (g : Game) (id : U8) (payment : interaction.ManaPool) (player : Player) : List ManaAbilityTrace.Event :=
  if player = g.actor then [.spend (total (amounts payment) 6),.produce (produced g id)] else []

theorem selected {decks g p ability id} (h : ActivatedInvariant.Domain decks g)
    (member : p ∈ (InteractionActivation.seat g).board.val) (identity : p.id = id)
    (definition : (Mana.facts p.card).ability = .Activated ability) : produced g id = amount ability.effect := by
  have found : (InteractionActivation.seat g).board.val.find? (fun q => q.id == id) = some p := by
    cases eq : (InteractionActivation.seat g).board.val.find? (fun q => q.id == id) with
    | none =>
      have absent := List.find?_eq_none.mp eq p member
      simp [identity] at absent
    | some q =>
      have belongs := List.mem_of_find?_eq_some eq
      have same : q.id = p.id := by simpa [identity] using List.find?_some eq
      have unique := InteractionIdentity.board_unique g h.structural.identities g.actor
      rw [InteractionInventory.actor_seat] at unique
      have equal := unique q belongs p member same
      rw [equal]
  simp only [produced,found,definition]

theorem nonland {card ability} (definition : (Mana.facts card).ability = .Activated ability) : ¬TwoDeck.land card.val := by
  intro land
  have choices : card = 0#usize ∨ card = 7#usize ∨ card = 19#usize ∨ card = 37#usize := by
    rcases land with land | land | land | land <;> scalar_tac
  rcases choices with rfl | rfl | rfl | rfl <;>
    simp [Mana.facts,Mana.catalog,cards.CATALOG] at definition

theorem counts {g id payment targets r} (effect : ActivatedAnnounceEffect.Effect g id payment targets r) : Counts g r := by
  obtain ⟨p,ability,paid,index,stack,member,identity,definition,cost,targets,lookup,result,rfl⟩ := effect
  have hl := nonland definition
  have flag : (p.card.val == 0 || p.card.val == 7 || p.card.val == 19 || p.card.val == 37) = false := by
    simpa [TwoDeck.land,Bool.or_eq_false_iff,beq_eq_false_iff_ne,not_or,and_assoc] using hl
  let before := (InteractionActivation.seat g).board
  have count : lands (before.set index {p with tapped := paid.tapped}).val = lands before.val ∧
      ready (before.set index {p with tapped := paid.tapped}).val = ready before.val := by
    simp only [alloc.vec.Vec.set_val_eq]
    exact ⟨lands_flags (flags_set land _ index.val p _ lookup rfl),
      ready_flags (flags_set Mana.available _ index.val p _ lookup (by simp [Mana.available,flag]))⟩
  intro player
  cases actor : g.actor <;> cases player <;>
    simpa [before,boardAt,TurnCleanup.seatAt,InteractionCleanup.seatAt,InteractionActivation.seat,TwoDeck.atPlayer,TwoDeck.player,
      OpeningTransition.actorIndex,Array.set_val_eq,actor] using count

theorem paid {ability source pool payment next}
    (cost : ActivatedCostSpec.Paid ability source pool payment next) :
    total (amounts payment) 6 ≤ total (amounts pool) 6 ∧
      total (amounts next.pool) 6 = total (amounts pool) 6 - total (amounts payment) 6 + amount ability.effect := by
  cases effect : ability.effect with
  | Mana kind n =>
    simp only [ActivatedCostSpec.Paid,effect] at cost
    obtain ⟨_,_,_,kind,number,rfl,exact⟩ := cost
    have bound : 4 < (amounts pool).length := by simp [amounts]
    have sum := total_increment (amounts pool) 4 6 bound
    rw [exact,sum]
    have zero : total (amounts ActivatedMana.zeroPool) 6 = 0 := by decide
    rw [zero]
    simp only [amount,number,show (4 : Nat) < 6 from by decide,ite_true]
    omega
  | Program program =>
    simp only [ActivatedCostSpec.Paid,effect] at cost
    have sum := conservation (amounts pool) (amounts payment) (amounts next.pool) 6 (fun j hj => (cost.2.2.2.2 j hj).2)
    simp only [amount,effect]
    exact ⟨by omega,by omega⟩

#print axioms selected
#print axioms counts
#print axioms paid
end ActivatedManaEvents
