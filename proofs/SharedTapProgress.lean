import SharedProgressRank
import SharedTapBoard
import ActivatedPotentialFrame

open Aeneas Aeneas.Std mtg_engine
namespace SharedTapProgress
open SharedProgressRank OpeningTransition InteractionActivation
open ActivatedPotential (total credit)
noncomputable section

/-- Tapping changes only the weighted available source/mana terms. Object,
future-event and allocation credits are unaffected by paying a tap cost. -/
theorem committed (g : Game) (p : Permanent) (index : Usize) (paid : activated.Paid)
    (selected : (seat g).board.val[index.val]? = some p) :
    priority (SharedTapBoard.committed g p index paid) + 12 * credit p.tapped + 3 * total (pool g) =
      priority g + 12 * credit paid.tapped + 3 * total paid.pool := by
  have tokens := SharedTapBoard.mapped (seat g).board index p paid.tapped selected
    TokenCapacity.board (by intros; rfl)
  have events := SharedTapBoard.mapped (seat g).board index p paid.tapped selected
    EventCapacity.board (by intros; rfl)
  have tokenSum := congrArg List.sum tokens
  have eventSum := congrArg List.sum events
  have sources := ActivatedPotentialFrame.board_credit (seat g).board.val index.val p paid.tapped selected
  cases actor : g.actor <;>
    simp [priority,TokenCapacity.remaining,TokenCapacity.seat,EventCapacity.seat,futureEvents,
      SharedPotential.unspent,SharedTapBoard.committed,actorIndex,seat,actor,Array.set_val_eq,
      alloc.vec.Vec.set_val_eq,pool,TwoDeck.atPlayer,TwoDeck.player] at tokenSum eventSum sources ⊢
  all_goals omega

theorem mana (g : Game) (p : Permanent) (index : Usize) (next : interaction.ManaPool)
    (selected : (seat g).board.val[index.val]? = some p) (untapped : p.tapped = false)
    (produced : total next = total (pool g) + 1) :
    withPass (SharedTapBoard.committed g p index ⟨next,true⟩) < withPass g := by
  have eq := committed g p index ⟨next,true⟩ selected
  simp only [untapped,credit,Bool.false_eq_true,↓reduceIte,produced] at eq
  unfold withPass
  split <;> split <;> omega

#print axioms committed
#print axioms mana
end
end SharedTapProgress
