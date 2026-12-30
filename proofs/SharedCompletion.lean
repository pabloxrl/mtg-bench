import SharedAvailable
import SharedReadyReplay
import SharedAcceptedProgress

open Aeneas Aeneas.Std mtg_engine
namespace SharedCompletion
noncomputable section

/-- A completed non-concession play consists solely of successful calls to
actual Rust transitions and ends at an engine outcome. No resource cutoff is
represented as completion. -/
inductive Play : Game → Nat → Game → Prop where
  | terminal (g : Game) (over : g.outcome ≠ none) : Play g 0 g
  | step {g middle last : Game} {n : Nat} (action : Action)
      (notConcede : action ≠ .Concede) (live : g.outcome = none)
      (actual : Game.apply g g.actor action = .ok (.Ok (),middle))
      (tail : Play middle n last) : Play g (n+1) last

theorem completes (decks : Fin 2 → cards.Deck) (g : Game) (before : SharedReadyAPI.Inv decks g) :
    ∃ (n : Nat) (last : Game), n ≤ SharedGameRank.rank g + 1 ∧ Play g n last ∧ last.outcome ≠ none := by
  have prove : ∀ bound : Nat, ∀ g : Game, SharedGameRank.rank g = bound → SharedReadyAPI.Inv decks g →
      ∃ (n : Nat) (last : Game), n ≤ bound + 1 ∧ Play g n last ∧ last.outcome ≠ none := by
    intro bound
    induction bound using Nat.strong_induction_on with
    | ind bound ih =>
      intro g rank before
      by_cases live : g.outcome = none
      · obtain ⟨actions,menu,ordered⟩ := InteractionEffects.exact_result _ _ (SharedGlobalMenu.total decks g before.live)
        obtain ⟨action,member,notConcede⟩ := SharedAvailable.menu decks g before live actions.val ordered
        obtain ⟨result,actual,legal,atomic,after⟩ := InteractionEffects.exact_result _ _ (SharedReadyAPI.applies decks g before g.actor action)
        have accepted : result.1 = .Ok () := legal.mpr ⟨live,rfl,actions.val,ordered,member⟩
        have call : Game.apply g g.actor action = .ok (.Ok (),result.2) := by simpa only [← accepted] using actual
        by_cases alive : result.2.outcome = none
        · have progress := SharedAcceptedProgress.accepted decks g (before.live live) live action actions menu ordered member notConcede
          rw [actual,WP.spec_ok] at progress
          have decrease := progress alive
          obtain ⟨n,last,length,path,over⟩ := ih (SharedGameRank.rank result.2) (by omega) result.2 rfl after
          exact ⟨n+1,last,by omega,Play.step action notConcede live call path,over⟩
        · exact ⟨1,result.2,by omega,Play.step action notConcede live call (Play.terminal _ alive),alive⟩
      · exact ⟨0,g,by omega,Play.terminal _ live,live⟩
  exact prove (SharedGameRank.rank g) g rfl before

/-- Every initialized live position has an actual non-concession continuation
to an engine outcome. Separate strict-history bounds exclude infinite accepted
live play; unsuccessful API requests may still stutter. -/
@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize)
    (requests : List (Player × Action)) :
    (do let g ← Game.new seed decks; InterfaceReplay.replay g requests) ⦃ last =>
      (last.outcome = none → ∃ (actions : alloc.vec.Vec Action) (action : Action) (next : Game),
        Game.legal_actions last = .ok actions ∧ action ∈ actions.val ∧ action ≠ .Concede ∧
        Game.apply last last.actor action = .ok (.Ok (),next)) ∧
      (∃ (n : Nat) (finished : Game), n ≤ 105840000 ∧ Play last n finished ∧ finished.outcome ≠ none) ⦄ := by
  apply WP.spec_mono (SharedReadyReplay.initialized seed decks requests)
  intro last ready
  constructor
  · intro live
    obtain ⟨actions,menu,ordered⟩ := InteractionEffects.exact_result _ _ (SharedGlobalMenu.total _ last ready.live)
    obtain ⟨action,member,notConcede⟩ := SharedAvailable.menu _ last ready live actions.val ordered
    obtain ⟨result,actual,legal,atomic,after⟩ := InteractionEffects.exact_result _ _ (SharedReadyAPI.applies _ last ready last.actor action)
    have accepted : result.1 = .Ok () := legal.mpr ⟨live,rfl,actions.val,ordered,member⟩
    exact ⟨actions,action,result.2,menu,member,notConcede,by simpa only [← accepted] using actual⟩
  · by_cases live : last.outcome = none
    · obtain ⟨n,finished,length,path,over⟩ := completes (OpeningRound.get decks) last ready
      have bound := SharedGameRankBound.bounded _ last (ready.live live)
      exact ⟨n,finished,by omega,path,over⟩
    · exact ⟨0,last,by omega,Play.terminal _ live,live⟩

#print axioms completes
#print axioms initialized
end
end SharedCompletion
