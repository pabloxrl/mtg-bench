import TokenObjects
import TokenIdentity
open Aeneas Aeneas.Std mtg_engine TokenAllocation TokenObjects
namespace TokenIdentity

def boardIds (g : Game) (player : Player) : List Nat :=
  ((seatAt g player).board.val.map view).map Prod.fst

/-- Preservation on the allocating seat. Initialization, cross-seat uniqueness
and the finite allocation budget remain obligations of game composition. -/
theorem preserves (g : Game) (origin : cards.Card) (definition : tokens.Definition)
    (player : Player) (amount : U16)
    (capacity : g.next_id.val + amount.val ≤ 240)
    (space : (seatAt g player).board.length + amount.val ≤ Usize.max)
    (unique : (boardIds g player).Nodup)
    (bound : ∀ x ∈ boardIds g player, x < g.next_id.val) :
    spells.Game.execute_instruction_loop1 g origin definition (.Fixed amount) player 0#u16
      ⦃ r => (boardIds r player).Nodup ∧
        ∀ x ∈ boardIds r player, x < r.next_id.val ∧ x < 240 ⦄ := by
  step with exact_objects g origin definition player amount capacity space
    as ⟨after, board, next, result, advanced, objects⟩
  subst after
  have shape : boardIds (updated g player board next) player =
      boardIds g player ++ ids g.next_id.val amount.val := by
    unfold boardIds
    rw [updated_seat]
    change (board.val.map view).map Prod.fst = _
    rw [objects, List.map_append]
    simp [created, ids, Function.comp_def]
  rw [shape]
  refine ⟨fresh _ _ _ unique bound, ?_⟩
  change ∀ x ∈ _, x < next.val ∧ x < 240
  rw [advanced]
  exact bounded _ _ _ bound capacity

#print axioms preserves
end TokenIdentity
