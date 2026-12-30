import SharedWindowHistory
import SharedGlobalReplay

open Aeneas Aeneas.Std mtg_engine
namespace SharedWindowReplay
noncomputable section

/-- After an arbitrary actual API prefix from any supported constructor pair,
every subsequent accepted in-window history is bounded. The phase-changing
empty-stack pass and concession are explicit boundaries, not truncated play. -/
@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (requests : List (Player × Action)) :
    (do let g ← Game.new seed decks; InterfaceReplay.replay g requests) ⦃ last =>
      last.outcome = none →
        (∀ (actions : alloc.vec.Vec Action) (action : Action),
          Game.legal_actions last = .ok actions → action ∈ actions.val →
          SharedWindowHistory.Within last action →
          Game.apply last last.actor action ⦃ r =>
            SharedProgressRank.withPass r.2 < SharedProgressRank.withPass last ⦄) ∧
        (∀ (n : Nat) (after : Game),
          SharedWindowHistory.History (OpeningRound.get decks) last n after → n ≤ 36961) ⦄ := by
  apply WP.spec_mono (SharedGlobalReplay.initialized seed decks requests)
  rintro last ⟨initial,opened,history,closed⟩ live
  constructor
  · intro actions action menu member within
    exact SharedWindowHistory.accepted _ last (closed live) live action actions menu member within
  · intro n after window
    exact SharedWindowHistory.bounded (closed live) window

#print axioms initialized
end
end SharedWindowReplay
