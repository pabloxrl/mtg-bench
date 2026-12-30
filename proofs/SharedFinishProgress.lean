import SharedGlobalFinish
import SharedGlobalProgressHelpers

open Aeneas Aeneas.Std mtg_engine
namespace SharedFinishProgress
open SharedGlobal SharedGlobalFinish
noncomputable section

@[step] theorem attacks (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (live : g.outcome = none) (phase : g.phase = .Attack) (point : g.priority_point = none) :
    Game.apply g g.actor .FinishAttacks ⦃ r => SharedGameRank.rank r.2 < SharedGameRank.rank g ⦄ := by
  have geometry := SharedGlobal.geometry decks g before
  have pending := before.pending (by simp [InteractionInvariant.HasPriority,point,phase])
  have domain := SharedAttackCore.domain (playerDecks decks) g before.state live phase point geometry.combat pending
  apply WP.spec_mono (SharedAttackAPI.finish_attacks g domain)
  rintro r ⟨ok,state⟩
  rw [state]
  have next := SharedGlobalFinish.preserves decks g before live point (Or.inl phase) .AfterAttackers (Or.inl rfl)
    (by simp [InteractionControl.Window,opened,phase])
  exact SharedGlobalProgressHelpers.advances decks g _ next live
    (Or.inl ⟨rfl,by simp [SharedStageRank.stage,point,phase]⟩)


@[step] theorem blocks (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (live : g.outcome = none) (phase : g.phase = .Block) (point : g.priority_point = none) :
    Game.apply g g.actor .FinishBlocks ⦃ r => SharedGameRank.rank r.2 < SharedGameRank.rank g ⦄ := by
  apply WP.spec_mono (SharedBlockAPI.finish_blocks g (SharedGlobalDeclarations.blockDomain decks g before live phase point))
  rintro r ⟨ok,state⟩
  rw [state]
  have next := SharedGlobalFinish.preserves decks g before live point (Or.inr phase) .AfterBlockers (Or.inr rfl)
    (by simp [InteractionControl.Window,opened,phase])
  exact SharedGlobalProgressHelpers.advances decks g _ next live
    (Or.inl ⟨rfl,by simp [SharedStageRank.stage,point,phase]⟩)



#print axioms attacks
#print axioms blocks
end
end SharedFinishProgress
