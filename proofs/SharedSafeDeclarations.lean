import SharedSafeState
import SharedGlobalDeclarations

open Aeneas Aeneas.Std mtg_engine
namespace SharedSafeDeclarations
open SharedGlobal SharedGlobalDeclarations

@[step] theorem attack (decks : Fin 2 → cards.Deck) (g : Game)
    (before : Live decks g) (live : g.outcome = none) (phase : g.phase = .Attack) (point : g.priority_point = none)
    (id : U8) (member : Action.Attack id ∈ SharedAttackAPI.attackMenu g) :
    Game.apply g g.actor (.Attack id) ⦃ r => r.1 = .Ok () ∧ SharedSafeState.Valid (playerDecks decks) r.2 ⦄ := by
  have noPriority : ¬ InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point,phase]
  have geometry := SharedGlobal.geometry decks g before
  have pending := before.pending noPriority
  have ready := SharedAttackCore.domain (playerDecks decks) g before.state live phase point geometry.combat pending
  apply WP.spec_mono (WP.spec_and
    (SharedAttackCore.applies (playerDecks decks) g before.state live phase point geometry.combat pending
      (before.flow.stack noPriority) (before.flow.mana noPriority) id member)
    (WP.spec_and
      (SharedCombatDeclarations.membership g ready before.combat live phase point (before.flow.activeActor point (Or.inl phase)) id member)
      (SharedAttackAPI.attack g ready id geometry.combat member)))
  rintro r ⟨core,⟨_,combat⟩,ok,index,p,board,cs,hi,selected,identity,hboard,hcs,state⟩
  refine ⟨ok,SharedSafeState.frame _ g r.2 (SharedSafeState.live decks g before live) core.2.toSpending ?_⟩
  rw [state]
  refine ⟨rfl,?_⟩
  intro j
  fin_cases j <;> cases actor : g.actor <;>
    simp [OpeningTransition.actorIndex,DeploymentAPI.seat,Array.set_val_eq,actor,TwoDeck.atPlayer,TwoDeck.player]

@[step] theorem block (decks : Fin 2 → cards.Deck) (g : Game)
    (before : Live decks g) (live : g.outcome = none) (phase : g.phase = .Block) (point : g.priority_point = none)
    (blocker attacker : U8) (member : Action.Block blocker attacker ∈ SharedBlockAPI.blockMenu g) :
    Game.apply g g.actor (.Block blocker attacker) ⦃ r => r.1 = .Ok () ∧ SharedSafeState.Valid (playerDecks decks) r.2 ⦄ := by
  have ready := blockDomain decks g before live phase point
  have zeroBefore := before.zero (Or.inl (by simp [phase]))
  apply WP.spec_mono (WP.spec_and
    (SharedBlockCore.applies (playerDecks decks) g before.state ready blocker attacker member)
    (WP.spec_and
      (SharedBlockMembership.membership g ready before.combat live phase point (before.flow.blockActor point phase) blocker attacker member)
      (SharedBlockAPI.block g ready blocker attacker member)))
  rintro r ⟨core,⟨_,combat⟩,ok,index,c,blocks,assigned,cs,hi,selected,identity,hblocks,amounts,hcs,state⟩
  refine ⟨ok,SharedSafeState.frame _ g r.2 (SharedSafeState.live decks g before live) core.2.toSpending ?_⟩
  rw [state]
  exact ⟨rfl,fun _ => le_refl _⟩

#print axioms attack
#print axioms block
end SharedSafeDeclarations
