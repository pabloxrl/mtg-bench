import SharedGlobal
import SharedCombatDeclarations
import SharedBlockMembership
import ActivatedFlowWindows

open Aeneas Aeneas.Std mtg_engine
namespace SharedGlobalDeclarations
open SharedGlobal

 theorem restored (decks : Fin 2 → cards.Deck) (g : Game)
    (core : SharedTurnCore.Core (playerDecks decks) g) (flow : ActivatedFlow.Valid g)
    (combat : SharedCombatMembership.Valid g) (zero : ActivatedAllocations.Zero g)
    (pending : g.triggers.pending.val = []) (closed : g.phase ≠ .Mulligan ∧ g.phase ≠ .Bottom) : Live decks g := by
  refine ⟨core,flow,combat,SharedAllocations.zero g combat zero,fun _ => zero,fun _ => pending,?_⟩
  intro opened
  rcases opened with m | b
  · exact False.elim (closed.1 m)
  · exact False.elim (closed.2 b)

 theorem blockDomain (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (live : g.outcome = none) (phase : g.phase = .Block) (point : g.priority_point = none) : SharedBlockAPI.BlockDomain g := by
  have geometry := SharedGlobal.geometry decks g before
  apply SharedBlockCore.domain (playerDecks decks) g before.state before.combat live phase point geometry.combat _
    (before.pending (by simp [InteractionInvariant.HasPriority,point,phase]))
  intro c hc
  have length := (before.allocations c hc).1
  exact ⟨geometry.blockers c hc,by rw [length]; exact geometry.blockers c hc⟩

@[step] theorem attack (decks : Fin 2 → cards.Deck) (g : Game)
    (before : Live decks g) (live : g.outcome = none) (phase : g.phase = .Attack) (point : g.priority_point = none)
    (id : U8) (member : Action.Attack id ∈ SharedAttackAPI.attackMenu g) :
    Game.apply g g.actor (.Attack id) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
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
  have zero := ActivatedAllocations.appended g r.2 (before.zero (Or.inl (by simp [phase]))) id
    (by simpa only [state,SharedAttackAPI.newCombat,CombatAPI.newCombat] using hcs)
  refine ⟨ok,fun _ => restored decks r.2 core.2 ?_ combat zero ?_ ?_⟩
  · rw [state]
    refine ⟨⟨before.flow.compatible.window,before.flow.compatible.closed⟩,before.flow.positive,?_,
      before.flow.stack,before.flow.mana,before.flow.activeActor,before.flow.blockActor,before.flow.snapshot⟩
    simp [ActivatedFlow.Quiet,phase]
  · rw [state]; exact pending
  · rw [state]; simp [phase]

@[step] theorem block (decks : Fin 2 → cards.Deck) (g : Game)
    (before : Live decks g) (live : g.outcome = none) (phase : g.phase = .Block) (point : g.priority_point = none)
    (blocker attacker : U8) (member : Action.Block blocker attacker ∈ SharedBlockAPI.blockMenu g) :
    Game.apply g g.actor (.Block blocker attacker) ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  have ready := blockDomain decks g before live phase point
  have zeroBefore := before.zero (Or.inl (by simp [phase]))
  apply WP.spec_mono (WP.spec_and
    (SharedBlockCore.applies (playerDecks decks) g before.state ready blocker attacker member)
    (WP.spec_and
      (SharedBlockMembership.membership g ready before.combat live phase point (before.flow.blockActor point phase) blocker attacker member)
      (SharedBlockAPI.block g ready blocker attacker member)))
  rintro r ⟨core,⟨_,combat⟩,ok,index,c,blocks,assigned,cs,hi,selected,identity,hblocks,amounts,hcs,state⟩
  have zero : ActivatedAllocations.Zero r.2 := by
    intro entry member
    obtain ⟨raw,hraw,rfl⟩ := List.mem_map.mp member
    rw [state] at hraw
    change raw ∈ cs.val at hraw
    rw [hcs] at hraw
    rcases List.mem_or_eq_of_mem_set hraw with old | new
    · exact zeroBefore _ (List.mem_map.mpr ⟨raw,old,rfl⟩)
    · have previous := zeroBefore _ (List.mem_map.mpr ⟨c,List.mem_of_getElem? selected,rfl⟩)
      simpa [new,TwoDeck.combat,amounts,List.map_append,List.sum_append] using previous
  refine ⟨ok,fun _ => restored decks r.2 core.2 ?_ combat zero ?_ ?_⟩
  · rw [state]
    refine ⟨⟨before.flow.compatible.window,before.flow.compatible.closed⟩,before.flow.positive,?_,
      before.flow.stack,before.flow.mana,before.flow.activeActor,before.flow.blockActor,before.flow.snapshot⟩
    simp [ActivatedFlow.Quiet,phase]
  · rw [state]
    exact before.pending (by simp [InteractionInvariant.HasPriority,point,phase])
  · rw [state]; simp [phase]

#print axioms attack
#print axioms block
end SharedGlobalDeclarations
