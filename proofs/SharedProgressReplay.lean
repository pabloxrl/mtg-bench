import SharedAcceptedHistory

open Aeneas Aeneas.Std mtg_engine
namespace SharedProgressReplay
noncomputable section

/-- Initialized actual API progress across opening, priority, combat, cleanup
and turns. Rejected calls can stutter; concession and terminal successors end
accepted live play. Availability of a non-concession successor is separate. -/
@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (requests : List (Player × Action)) :
    (do let g ← Game.new seed decks; InterfaceReplay.replay g requests) ⦃ last =>
      last.outcome = none →
        (∀ (actions : alloc.vec.Vec Action) (action : Action),
          Game.legal_actions last = .ok actions → action ∈ actions.val → action ≠ .Concede →
          Game.apply last last.actor action ⦃ r =>
            r.2.outcome = none → SharedGameRank.rank r.2 < SharedGameRank.rank last ⦄) ∧
        (∀ (n : Nat) (after : Game), SharedAcceptedHistory.History last n after → n < 105840000) ⦄ := by
  apply WP.spec_mono (SharedGlobalReplay.initialized seed decks requests)
  rintro last ⟨initial,opened,history,closed⟩ live
  constructor
  · intro actions action menu member concession
    have ordered := SharedGlobalMenu.total (OpeningRound.get decks) last closed
    rw [menu,WP.spec_ok] at ordered
    exact SharedAcceptedProgress.accepted _ last (closed live) live action actions menu ordered member concession
  · intro n after path
    exact SharedAcceptedHistory.bounded _ (closed live) path

#print axioms initialized
end
end SharedProgressReplay
