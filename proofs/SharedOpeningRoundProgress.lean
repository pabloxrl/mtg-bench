import SharedOpeningProgress

open Aeneas Aeneas.Std mtg_engine
namespace SharedOpeningRoundProgress
open OpeningTransition OpeningRound Mulligan SharedGameRank SharedStageRank SharedOpeningMeasure
noncomputable section

theorem resolved (decks : Fin 2 → cards.Deck) (g : Game) (m : Bool)
    (before : OpeningInvariant.Inv decks g) (phase : g.phase = .Mulligan)
    (legal : m = true → (OpeningRound.get g.mulligans (OpeningTransition.actorFin g.actor)).val < 7)
    (ss : Array Seat 2#usize) (kk : Array Bool 2#usize) (mm bb : Array U8 2#usize)
    (result : ∀ p, Resolved (OpeningRound.get (declared g m).declarations p) (OpeningRound.get g.seats p) (OpeningRound.get g.kept p)
      (OpeningRound.get g.mulligans p) (OpeningRound.get g.bottom p) (OpeningRound.get ss p) (OpeningRound.get kk p) (OpeningRound.get mm p) (OpeningRound.get bb p)) :
    mm.val[0].val + mm.val[1].val ≤ 14 ∧ bb.val[0].val + bb.val[1].val ≤ 14 ∧
      (g.mulligans.val[0].val + g.mulligans.val[1].val < mm.val[0].val + mm.val[1].val ∨
        (kk.val[0] = true ∧ kk.val[1] = true ∧ bb.val[0].val = 0 ∧ bb.val[1].val = 0)) := by
  have base := OpeningInvariant.declared_base before phase m legal
  have seat0 := (before.seats 0).resolved (base.declarations 0) (result 0)
  have seat1 := (before.seats 1).resolved (base.declarations 1) (result 1)
  have zero := before.stage
  simp only [OpeningInvariant.Stage,phase] at zero
  have zero0 := zero.1 0
  have zero1 := zero.1 1
  have result0 := result 0
  have result1 := result 1
  have count0 := seat0.count_le
  have count1 := seat1.count_le
  have bottom0 := seat0.bottom_le
  have bottom1 := seat1.bottom_le
  simp [OpeningRound.get] at count0 count1 bottom0 bottom1 zero0 zero1 result0 result1
  refine ⟨by omega,by omega,?_⟩
  unfold Resolved at result0 result1
  split_ifs at result0 with draw0 <;> split_ifs at result1 with draw1
  · exact Or.inl (by omega)
  · exact Or.inl (by rcases result1 with ⟨_,_,eq,_⟩; rw [eq]; omega)
  · exact Or.inl (by rcases result0 with ⟨_,_,eq,_⟩; rw [eq]; omega)
  · rcases result0 with ⟨_,keep0,eq0,bot0⟩
    rcases result1 with ⟨_,keep1,eq1,bot1⟩
    exact Or.inr ⟨keep0,keep1,by simpa [bot0] using zero0,by simpa [bot1] using zero1⟩

#print axioms resolved
end
end SharedOpeningRoundProgress
