import ManaOrderSpellTransport
import ManaColorLand

open Aeneas Aeneas.Std mtg_engine
namespace ManaOrderDestructionTransport
open ManaObservation ManaOrder ManaOrderCleanup

@[simp] theorem retained_project (ps : List Permanent) (id : U8) :
    board (SpellDestroy.retained id ps) = SpellDestroy.retained id (board ps) := by
  simp [board,SpellDestroy.retained,List.filter_map,Function.comp_def]

@[simp] theorem removed_project (ps : List Permanent) (id : U8) :
    SpellDestroy.removed id (board ps) = SpellDestroy.removed id ps := by
  simp [board,SpellDestroy.removed,List.filter_map,Function.comp_def,List.map_map]

theorem seats {s t : Seat} {sg tg : alloc.vec.Vec cards.Card} {sb tb : alloc.vec.Vec Permanent} {id : U8}
    (same : Seats s t) (left : SpellDestroy.SeatResult s id sg sb) (right : SpellDestroy.SeatResult t id tg tb)
    (safe : ∀ p ∈ s.board.val, TwoDeck.land p.card.val → p.id ≠ id)
    (safe' : ∀ p ∈ t.board.val, TwoDeck.land p.card.val → p.id ≠ id) :
    Seats {s with graveyard := sg,board := sb} {t with graveyard := tg,board := tb} := by
  have la := ManaColorLand.counts (SpellLandPreservation.retained s.board.val id safe)
  have rb := ManaColorLand.counts (SpellLandPreservation.retained t.board.val id safe')
  have colors : ManaColorOrder.Covers sb.val tb.val := by
    rw [left.2,right.2]
    constructor
    · rw [la.1,rb.1]; exact same.colors.1
    · intro color; rw [la.2 color,rb.2 color]; exact same.colors.2 color
  refine {same with graveyard := ?_,board := ⟨?_,colors.1⟩,colors := colors}
  · apply alloc.vec.Vec.ext
    rw [left.1,right.1,same.graveyard,← removed_project s.board.val id,← removed_project t.board.val id,same.board.1]
  · rw [left.2,right.2,retained_project,retained_project,same.board.1]

theorem game {g h a b : Game} {id : U8} (same : State g h)
    (left : SpellDestroy.Destroyed g id a) (right : SpellDestroy.Destroyed h id b)
    (safe : ∀ p ∈ InteractionLandDamage.board g, TwoDeck.land p.card.val → p.id ≠ id)
    (safe' : ∀ p ∈ InteractionLandDamage.board h, TwoDeck.land p.card.val → p.id ≠ id) : State a b := by
  obtain ⟨ga0,ga1,ba0,ba1,ha0,ha1,rfl⟩ := left
  obtain ⟨gb0,gb1,bb0,bb1,hb0,hb1,rfl⟩ := right
  have zero := seats (ManaOrderCleanup.seats same .One) ha0 hb0
    (fun p hp => safe p (List.mem_append_left _ hp))
    (fun p hp => safe' p (List.mem_append_left _ hp))
  have one := seats (ManaOrderCleanup.seats same .Two) ha1 hb1
    (fun p hp => safe p (List.mem_append_right _ hp))
    (fun p hp => safe' p (List.mem_append_right _ hp))
  have pair := ManaOrderSpellTransport.pair same zero one
  simpa [SpellDestroy.update,SpellDestroy.seatAt,Array.set_val_eq,TurnCleanup.seatAt,InteractionCleanup.seatAt,TwoDeck.atPlayer,TwoDeck.player] using pair

end ManaOrderDestructionTransport
