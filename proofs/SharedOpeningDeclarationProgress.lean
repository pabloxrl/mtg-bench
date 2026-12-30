import SharedOpeningRoundProgress

open Aeneas Aeneas.Std mtg_engine
namespace SharedOpeningDeclarationProgress
open OpeningTransition OpeningRound Mulligan SharedGameRank SharedStageRank SharedOpeningMeasure
noncomputable section

theorem declaration (decks : Fin 2 → cards.Deck) (g r : Game) (m : Bool)
    (before : OpeningInvariant.Inv decks g) (phase : g.phase = .Mulligan)
    (legal : m = true → (OpeningRound.get g.mulligans (OpeningTransition.actorFin g.actor)).val < 7)
    (after : SharedGlobal.Live decks r) (effect : DeclarationEffect g m r) : rank r < rank g := by
  have point : g.priority_point = none := by simpa [phase] using before.point
  have stages := before.stage
  simp only [OpeningInvariant.Stage,phase] at stages
  have empty := (OpeningInvariant.pending_actor g stages.2).2
  simp only [DeclarationEffect] at effect
  split at effect
  · subst r
    apply SharedOpeningProgress.advances decks g _ before (Or.inl phase) after rfl
    apply Or.inr
    constructor
    · simp [stage,declared,point,phase]
    · simp only [decision, InteractionInvariant.HasPriority, declared, point, phase, Option.isSome_none, Bool.false_eq_true, reduceIte]
      change score (declared g m) < score g
      have decreased := SharedOpeningProgress.declared_score g m empty
      omega
  · obtain ⟨ss,rr,kk,mm,bb,result,rfl⟩ := effect
    have bounds := SharedOpeningRoundProgress.resolved decks g m before phase legal ss kk mm bb result
    let middle : Game := {declared g m with seats := ss,rng := rr,kept := kk,mulligans := mm,bottom := bb, declarations := Array.repeat 2#usize none}
    change rank (advanceGame middle) < rank g
    apply SharedOpeningProgress.advances decks g _ before (Or.inl phase) after (advance_turn middle)
    rcases bounds.2.2 with drawn | kept
    · rcases advance_open middle point with ⟨stage,decision⟩ | next
      · refine Or.inr ⟨stage,?_⟩
        rw [decision]
        have old0 := (before.seats 0).count_le
        have old1 := (before.seats 1).count_le
        simp only [OpeningRound.get] at old0 old1
        simp [score,middle,declared,Array.repeat]
        split_ifs <;> omega
      · exact Or.inl next
    · apply Or.inl
      simp [advanceGame,middle,declared,kept.1,kept.2.1,kept.2.2.1,kept.2.2.2,stage]

@[step] theorem accepted (decks : Fin 2 → cards.Deck) (g : Game)
    (before : SharedGlobal.Live decks g) (phase : g.phase = .Mulligan) (m : Bool)
    (legal : m = true → (OpeningRound.get g.mulligans (OpeningTransition.actorFin g.actor)).val < 7) :
    Game.apply g g.actor (if m then .Mulligan else .Keep) ⦃ r =>
      r.2.outcome = none → rank r.2 < rank g ⦄ := by
  have opened := before.opening (Or.inl phase)
  apply WP.spec_mono (OpeningInvariant.declaration_preserves opened phase m legal)
  exact fun r h alive => declaration decks g r.2 m opened phase legal (SharedGlobal.opening decks r.2 h.2.1) h.2.2

@[step] theorem bottom (decks : Fin 2 → cards.Deck) (g : Game)
    (before : SharedGlobal.Live decks g) (phase : g.phase = .Bottom) (index : Usize)
    (legal : index.val < (OpeningRound.get g.seats (OpeningTransition.actorFin g.actor)).hand.length) :
    Game.apply g g.actor (.Bottom index) ⦃ r => r.2.outcome = none → rank r.2 < rank g ⦄ := by
  have opened := before.opening (Or.inr phase)
  apply WP.spec_mono (OpeningInvariant.bottom_preserves opened phase index legal)
  exact fun r h alive => SharedOpeningProgress.bottom decks g r.2 index opened phase
    (SharedGlobal.opening decks r.2 h.2.1) h.2.2

#print axioms declaration
#print axioms accepted
#print axioms bottom
end
end SharedOpeningDeclarationProgress
