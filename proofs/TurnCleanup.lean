import InteractionCleanup

open Aeneas Aeneas.Std mtg_engine
namespace TurnCleanup

abbrev seatAt := InteractionCleanup.seatAt
abbrev Cleared := InteractionCleanup.Cleared
abbrev Readied := InteractionCleanup.Readied
abbrev Effect := InteractionCleanup.Effect

@[simp] theorem other_other (p : Player) : Foundation.other (Foundation.other p) = p := by
  cases p <;> rfl

/-- The actual cleanup clears damage, advances the turn, untaps, and opens
    upkeep priority. The separate upkeep boundary performs the draw. -/
@[step] theorem cleanup (g : Game)
    (hb : ∀ p, (seatAt g p).board.length ≤ 40)
    (ht : g.turn.val < 83) :
    Game.cleanup g ⦃ r => Effect g r ⦄ :=
  InteractionCleanup.cleanup g hb (by omega)

end TurnCleanup
