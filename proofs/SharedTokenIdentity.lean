import TokenIdentityBridge
import InteractionIdentity

open Aeneas Aeneas.Std mtg_engine
namespace SharedTokenIdentity
noncomputable section

/-- The allocated interval is fresh across both battlefields, including when
new tokens are inserted before the other seat's older objects. -/
theorem preserves (g : Game) (origin : cards.Card) (definition : tokens.Definition)
    (player : Player) (amount : U16) (board : alloc.vec.Vec Permanent) (next : U8)
    (fresh : InteractionIdentity.Fresh g)
    (advanced : next.val = g.next_id.val + amount.val)
    (objects : board.val.map TokenObjects.view = (TokenAllocation.seatAt g player).board.val.map TokenObjects.view ++
      TokenObjects.created g.next_id.val origin definition amount.val) :
    InteractionIdentity.Fresh (TokenObjects.updated g player board next) := by
  have mapped := congrArg (List.map Prod.fst) objects
  have boardShape : board.val.map (fun p => p.id.val) =
      (TokenAllocation.seatAt g player).board.val.map (fun p => p.id.val) ++ TokenIdentity.ids g.next_id.val amount.val := by
    simpa [List.map_append,List.map_map,Function.comp_def,TokenObjects.view,TokenObjects.created,TokenIdentity.ids] using mapped
  have shape : (InteractionIdentity.ids (TokenObjects.updated g player board next)).Perm
      (InteractionIdentity.ids g ++ TokenIdentity.ids g.next_id.val amount.val) := by
    cases player <;>
      simp [InteractionIdentity.ids,TokenObjects.updated,TokenAllocation.seatAt,TokenAllocation.seatIndex,
        Array.set_val_eq,boardShape,List.append_assoc]
    exact List.perm_append_comm.append_left _
  constructor
  · intro id member
    have present := shape.mem_iff.mp member
    change id < next.val
    rw [advanced]
    rcases List.mem_append.mp present with old | added
    · have before := fresh.below id old
      omega
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp added
      have bound := List.mem_range.mp hi
      omega
  · exact shape.nodup_iff.mpr (TokenIdentity.fresh _ _ _ fresh.unique fresh.below)

/-- The global natural-ID invariant implies unique runtime U8 handles. -/
theorem unique (g : Game) (fresh : InteractionIdentity.Fresh g) :
    ((g.seats.val[0].board.val ++ g.seats.val[1].board.val).map Permanent.id).Nodup := by
  apply List.Nodup.of_map (f := fun id : U8 => id.val)
  simpa [InteractionIdentity.ids,List.map_append,List.map_map,Function.comp_def] using fresh.unique

#print axioms preserves
#print axioms unique
end
end SharedTokenIdentity
