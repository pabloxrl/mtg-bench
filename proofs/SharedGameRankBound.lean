import SharedGameRank

open Aeneas Aeneas.Std mtg_engine
namespace SharedGameRankBound
open SharedGameRank
noncomputable section

theorem decision_bound (decks : Fin 2 → cards.Deck) (g : Game) (h : SharedGlobal.Live decks g) :
    decision g < 60000 := by
  by_cases priority : InteractionInvariant.HasPriority g
  · rw [window_decision g priority]
    have bound := (SharedProgressRank.bounded (SharedGlobal.playerDecks decks) g h.state.toSpending).2
    omega
  · have hand : (InteractionActivation.seat g).hand.length ≤ 40 := by
      have total := SharedInventory.total (SharedGlobal.playerDecks decks) g h.state.inventory g.actor
      simp only [SharedInventory.inventory,SpellDestroy.seatInventory,List.length_append,InteractionInventory.actor_seat] at total
      change (InteractionActivation.seat g).hand.val.length ≤ 40
      omega
    have bottom0 : g.bottom.val[0].val ≤ 255 := by scalar_tac
    have bottom1 : g.bottom.val[1].val ≤ 255 := by scalar_tac
    cases phase : g.phase <;> simp only [decision,priority,↓reduceIte,phase]
    all_goals first | (split_ifs <;> omega) | omega

theorem bounded (decks : Fin 2 → cards.Deck) (g : Game) (h : SharedGlobal.Live decks g) :
    rank g < 105840000 := by
  have stage := SharedStageRank.bounded g
  have decision := decision_bound decks g h
  unfold rank SharedStageRank.outer
  omega

#print axioms decision_bound
#print axioms bounded
end
end SharedGameRankBound
