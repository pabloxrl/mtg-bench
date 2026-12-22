import ActivatedAllocationCombat
import ActivatedAllocationClock
import AdvancedFinish

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedAllocationPlan
open ActivatedGlobal CombatReach ActivatedWindowFrames AdvancedAllocationTargets

theorem start_reach {decks g} (h : State decks g)
    (phase : g.phase = .Block) (point : g.priority_point = none)
    (protocol : g.priority = ⟨g.active,g.active,false⟩) (live : g.outcome = none) :
    Reach Game.apply 3 g (fun r => State decks r ∧ AdvancedFinish.AfterPools g r) := by
  have domain := ActivatedBlock.block_domain (playerDecks decks) g (h.1 live).state.live.combat.turn
    (h.1 live).state.live.combat.combat live phase point
  refine ⟨.FinishBlocks,WP.spec_mono (WP.spec_and (ActivatedPendingReplay.applies decks g h.1 h.2 g.actor .FinishBlocks)
    (CombatAPI.finish_blocks g domain)) ?_⟩
  rintro ⟨result,r⟩ ⟨⟨inv,pending⟩,ok,exact⟩
  have hr : State decks r := ⟨inv,pending⟩
  change r = InteractionCombatAdvance.opened g .AfterBlockers at exact
  subst r
  have empty : g.stack.val = [] := (h.1 live).flow.stack (by simp [InteractionInvariant.HasPriority,point,phase])
  refine ⟨ok,.Pass,WP.spec_mono (waiting hr live (by simp [InteractionInvariant.HasPriority,InteractionCombatAdvance.opened]) rfl) ?_⟩
  rintro ⟨result,r⟩ ⟨ok,hr,rfl⟩
  have member : Action.Pass ∈ SpellLegalMenu.menu (waited (InteractionCombatAdvance.opened g .AfterBlockers)) := by
    simp [SpellLegalMenu.menu,SpellGameMenu.priority,waited,InteractionCombatAdvance.opened]
  refine ⟨ok,.Pass,WP.spec_mono (WP.spec_and (passes hr live (by simp [InteractionInvariant.HasPriority,waited,InteractionCombatAdvance.opened]))
    (ActivatedAllocationClock.blockers decks _ (hr.1 live) live phase rfl member rfl empty)) ?_⟩
  rintro ⟨result,r⟩ ⟨⟨ok,hr,effect⟩,_,clock⟩
  simp only [ActivatedPassEffect.Effect,waited,InteractionCombatAdvance.opened,empty,↓reduceIte] at effect
  obtain ⟨pool,zero,started,snapshot,frame,transition⟩ := effect
  refine ⟨ok,hr,pool,started,zero,?_,?_,transition,clock⟩
  · exact snapshot
  · simpa [ActivatedDamageEntry.entering,cleared,AdvancedGameDomain.prepare,point,protocol] using frame

#print axioms start_reach
end ActivatedAllocationPlan
