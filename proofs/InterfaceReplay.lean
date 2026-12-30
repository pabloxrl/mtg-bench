import InterfaceAPI
import InterfaceReplaySpec

open Aeneas Aeneas.Std mtg_engine
namespace InterfaceReplay

theorem total {decks g} (h : InterfaceSafety.Domain decks g) (xs : List (Player × Action)) :
    replay g xs ⦃ r => InterfaceSafety.Domain decks r ⦄ := by
  induction xs generalizing g with
  | nil => simpa [replay] using h
  | cons x xs ih =>
    unfold replay
    step with InterfaceAPI.preserves h x.1 x.2 as ⟨result,r,hr⟩
    exact ih hr

/-- Finite seeded replay always returns a complete state, even when the log
    contains wrong-player, illegal or post-terminal attempts. -/
theorem seeded_total (seed : U64) (decks : Array cards.Deck 2#usize)
    (legacy : LegacyRegistry.Decks (ActivatedGlobal.playerDecks (OpeningRound.get decks)))
    (xs : List (Player × Action)) :
    (do let g ← Game.new seed decks; replay g xs) ⦃ r =>
      InterfaceSafety.Domain (OpeningRound.get decks) r ⦄ := by
  step with InterfaceSafety.initialized seed decks legacy as ⟨g,hg⟩
  exact total hg xs

theorem isolated_total {decks g} (h : InterfaceSafety.Domain decks g) (xs : List (Player × Action)) :
    ∃ r, (do
      let original ← Game.Insts.CoreCloneClone.clone g
      let sibling ← Game.Insts.CoreCloneClone.clone g
      let branch ← Game.Insts.CoreCloneClone.clone g
      let changed ← replay branch xs
      .ok (original,sibling,changed)) = .ok (g,g,r) ∧ InterfaceSafety.Domain decks r := by
  obtain ⟨r,hr,hinv⟩ := InterfaceClone.returns (total h xs)
  exact ⟨r,by rw [isolated,hr]; simp,hinv⟩

end InterfaceReplay
