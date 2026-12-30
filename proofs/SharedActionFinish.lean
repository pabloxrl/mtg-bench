import SharedActionEffect
import SharedGlobalFinish

open Aeneas Aeneas.Std mtg_engine
namespace SharedActionFinish
open SharedGlobal

@[step] theorem finish_attacks (decks : Fin 2 → cards.Deck) (g : Game)
    (before : Live decks g) (live : g.outcome = none) (phase : g.phase = .Attack) (point : g.priority_point = none) :
    Game.apply g g.actor .FinishAttacks ⦃ r => SharedActionEffect.Effect g .FinishAttacks r.2 ⦄ := by
  have geometry := SharedGlobal.geometry decks g before
  have pending := before.pending (by simp [InteractionInvariant.HasPriority,point,phase])
  have domain := SharedAttackCore.domain (playerDecks decks) g before.state live phase point geometry.combat pending
  apply WP.spec_mono (SharedAttackAPI.finish_attacks g domain)
  rintro r ⟨_,state⟩
  exact state

@[step] theorem finish_blocks (decks : Fin 2 → cards.Deck) (g : Game)
    (before : Live decks g) (live : g.outcome = none) (phase : g.phase = .Block) (point : g.priority_point = none) :
    Game.apply g g.actor .FinishBlocks ⦃ r => SharedActionEffect.Effect g .FinishBlocks r.2 ⦄ := by
  apply WP.spec_mono (SharedBlockAPI.finish_blocks g (SharedGlobalDeclarations.blockDomain decks g before live phase point))
  rintro r ⟨_,state⟩
  exact state

#print axioms finish_attacks
#print axioms finish_blocks
end SharedActionFinish
