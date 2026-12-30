import AdvancedResolve
import SharedTemporaryFrames
import EventCapacity
import TokenCapacity
import CounterCapacity

open Aeneas Aeneas.Std mtg_engine
namespace SharedCombatProjection

/-- Marking damage preserves every other object field, including token
identity, counters and the source card used for captured abilities. -/
theorem mapped {before after : Seat} {damage : Array U16 240#usize}
    (effect : AdvancedResolve.Marked before after damage)
    {α : Type} (f : TwoDeck.Permanent → α)
    (stable : ∀ p : TwoDeck.Permanent, ∀ n : Nat, f {p with damage := n} = f p) :
    after.board.val.map (fun p => f (TwoDeck.permanent p)) =
      before.board.val.map (fun p => f (TwoDeck.permanent p)) := by
  have same := congrArg (List.map f) effect.board
  simpa only [List.map_map,Function.comp_def,CombatMark.marked,stable] using same

def erased (p : Permanent) : Permanent := {p with damage := 0#u16}

theorem erased_board {before after : Seat} {damage : Array U16 240#usize}
    (effect : AdvancedResolve.Marked before after damage) :
    after.board.val.map erased = before.board.val.map erased := by
  apply (List.map_inj_right CombatMark.permanent_injective).mp
  have same := mapped effect (fun p => {p with damage := 0}) (by intros; rfl)
  simpa only [List.map_map,Function.comp_def,erased,TwoDeck.permanent,show (0#u16).val = 0 from rfl] using same

/-- A reusable frame for resource counters and provenance projections that
are independent of marked damage. -/
theorem mapped_actual {before after : Seat} {damage : Array U16 240#usize}
    (effect : AdvancedResolve.Marked before after damage)
    {α : Type} (f : Permanent → α) (stable : ∀ p, f (erased p) = f p) :
    after.board.val.map f = before.board.val.map f := by
  have same := congrArg (List.map f) (erased_board effect)
  simpa only [List.map_map,Function.comp_def,stable] using same

theorem token_credit {before after : Seat} {damage : Array U16 240#usize}
    (effect : AdvancedResolve.Marked before after damage) :
    TokenCapacity.seat after = TokenCapacity.seat before := by
  have same := mapped_actual effect TokenCapacity.board (by intros; rfl)
  simp only [TokenCapacity.seat,effect.hand,effect.library,same]

theorem counter_credit {before after : Seat} {damage : Array U16 240#usize}
    (effect : AdvancedResolve.Marked before after damage) :
    CounterCapacity.seat after = CounterCapacity.seat before := by
  have same := mapped_actual effect CounterCapacity.board (by intros; rfl)
  simp only [CounterCapacity.seat,effect.hand,effect.library,same]

theorem event_credit {before after : Seat} {damage : Array U16 240#usize}
    (effect : AdvancedResolve.Marked before after damage) :
    EventCapacity.seat after = EventCapacity.seat before := by
  have same := mapped_actual effect EventCapacity.board (by intros; rfl)
  simp only [EventCapacity.seat,effect.hand,effect.library,same]

theorem inventory {before after : Seat} {damage : Array U16 240#usize}
    (effect : AdvancedResolve.Marked before after damage) :
    SpellDestroy.seatInventory after = SpellDestroy.seatInventory before := by
  have same := congrArg (fun ps : List TwoDeck.Permanent =>
    (ps.filter (fun p => p.token.isNone)).map TwoDeck.Permanent.card) effect.board
  have projected : ((after.board.val.filter (fun p => p.token.isNone)).map Permanent.card).map UScalar.val =
      ((before.board.val.filter (fun p => p.token.isNone)).map Permanent.card).map UScalar.val := by
    simpa [List.filter_map,List.map_map,Function.comp_def,CombatMark.marked,TwoDeck.permanent] using same
  have cards := (List.map_inj_right (fun a b he => UScalar.eq_of_val_eq he)).mp projected
  simp [SpellDestroy.seatInventory,effect.hand,effect.library,effect.graveyard,cards]

theorem identities {before after : Seat} {damage : Array U16 240#usize}
    (effect : AdvancedResolve.Marked before after damage) :
    after.board.val.map (fun p => p.id.val) = before.board.val.map (fun p => p.id.val) :=
  mapped effect TwoDeck.Permanent.id (by intros; rfl)

theorem counters {before after : Seat} {damage : Array U16 240#usize}
    (effect : AdvancedResolve.Marked before after damage) :
    after.board.val.map (fun p => p.plus_one_counters.val) =
      before.board.val.map (fun p => p.plus_one_counters.val) :=
  mapped effect TwoDeck.Permanent.plusOneCounters (by intros; rfl)

theorem temporary {before after : Seat} {damage : Array U16 240#usize}
    (effect : AdvancedResolve.Marked before after damage) :
    after.board.val.map SharedTemporaryFrames.stats = before.board.val.map SharedTemporaryFrames.stats :=
  mapped effect (fun p => (p.temporaryPower,p.temporaryToughness)) (by intros; rfl)

#print axioms mapped
#print axioms erased_board
#print axioms mapped_actual
#print axioms inventory
#print axioms identities
#print axioms counters
#print axioms temporary
end SharedCombatProjection
