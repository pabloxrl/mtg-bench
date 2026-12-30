import SharedBoundaryReady
import SharedDeclarationSpec
import SharedGlobalFinish

open Aeneas Aeneas.Std mtg_engine
namespace SharedReadyDeclarations
open SharedGlobal OpeningTransition

@[step] theorem attack (decks : Fin 2 → cards.Deck) (g : Game)
    (before : Live decks g) (live : g.outcome = none) (phase : g.phase = .Attack) (point : g.priority_point = none)
    (id : U8) (member : Action.Attack id ∈ SharedAttackAPI.attackMenu g) :
    Game.apply g g.actor (.Attack id) ⦃ r => SharedDecisionReady.Ready r.2 ⦄ := by
  have noPriority : ¬ InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point,phase]
  have geometry := SharedGlobal.geometry decks g before
  have domain := SharedAttackCore.domain (playerDecks decks) g before.state live phase point geometry.combat (before.pending noPriority)
  apply WP.spec_mono (SharedAttackAPI.attack g domain id geometry.combat member)
  intro r h
  obtain ⟨_,i,p,board,combat,_,_,_,_,_,state⟩ := h
  rw [state]
  exact SharedBoundaryReady.other_phase _ (by simp [phase]) (by simp [phase])

@[step] theorem block (decks : Fin 2 → cards.Deck) (g : Game)
    (before : Live decks g) (live : g.outcome = none) (phase : g.phase = .Block) (point : g.priority_point = none)
    (blocker attacker : U8) (member : Action.Block blocker attacker ∈ SharedBlockAPI.blockMenu g) :
    Game.apply g g.actor (.Block blocker attacker) ⦃ r => SharedDecisionReady.Ready r.2 ⦄ := by
  apply WP.spec_mono (SharedBlockAPI.block g (SharedGlobalDeclarations.blockDomain decks g before live phase point) blocker attacker member)
  intro r h
  obtain ⟨_,i,c,blocks,assigned,combat,_,_,_,_,_,_,state⟩ := h
  rw [state]
  exact SharedBoundaryReady.other_phase _ (by simp [phase]) (by simp [phase])

@[step] theorem finish_attacks (decks : Fin 2 → cards.Deck) (g : Game)
    (before : Live decks g) (live : g.outcome = none) (phase : g.phase = .Attack) (point : g.priority_point = none) :
    Game.apply g g.actor .FinishAttacks ⦃ r => SharedDecisionReady.Ready r.2 ⦄ := by
  have geometry := SharedGlobal.geometry decks g before
  have pending := before.pending (by simp [InteractionInvariant.HasPriority,point,phase])
  have domain := SharedAttackCore.domain (playerDecks decks) g before.state live phase point geometry.combat pending
  apply WP.spec_mono (SharedAttackAPI.finish_attacks g domain)
  rintro r ⟨_,state⟩
  rw [state]
  exact SharedBoundaryReady.other_phase _ (by simp [phase]) (by simp [phase])

@[step] theorem finish_blocks (decks : Fin 2 → cards.Deck) (g : Game)
    (before : Live decks g) (live : g.outcome = none) (phase : g.phase = .Block) (point : g.priority_point = none) :
    Game.apply g g.actor .FinishBlocks ⦃ r => SharedDecisionReady.Ready r.2 ⦄ := by
  apply WP.spec_mono (SharedBlockAPI.finish_blocks g (SharedGlobalDeclarations.blockDomain decks g before live phase point))
  rintro r ⟨_,state⟩
  rw [state]
  exact SharedBoundaryReady.other_phase _ (by simp [phase]) (by simp [phase])

#print axioms finish_attacks
#print axioms finish_blocks
#print axioms attack
#print axioms block
end SharedReadyDeclarations
