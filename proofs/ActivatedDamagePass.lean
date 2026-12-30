import ActivatedDamageStart

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedDamagePass
open ActivatedWindowFrames

theorem cleared_domain (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedResponseDomain.Domain decks g) (_live : g.outcome = none)
    (empty : g.stack.val = []) (pool : interaction.ManaPool)
    (zero : InteractionMana.amounts pool = List.replicate 6 0) :
    ActivatedResponseDomain.Domain decks (cleared g pool) := by
  have protocol := domain.state.live.combat.turn.state.core.structural.protocol
  have state := reset decks g (cleared g pool) domain.state.live.combat.turn.state empty rfl rfl rfl rfl
    ⟨protocol.active,fun _ => protocol.active⟩
    ⟨domain.state.live.combat.turn.state.geometry.combat,domain.state.live.combat.turn.state.geometry.blockers⟩
    (cleared_pools g pool zero)
  have clock : ActivatedDrawClock.Bounded (cleared g pool) := domain.state.live.combat.turn.clock
  have combat := ActivatedCombatPost.same g (cleared g pool) domain.state.live.combat.combat rfl rfl rfl
  have life : ActivatedLifeClock.Bounded (cleared g pool) := domain.state.live.life
  exact ⟨⟨⟨⟨⟨state,clock⟩,combat⟩,life⟩,domain.state.tight⟩,domain.zero⟩

@[step] theorem blockers (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedResponseDomain.Domain decks g) (live : g.outcome = none)
    (phase : g.phase = .Block) (point : g.priority_point = some .AfterBlockers)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (passed : g.priority.passed = true)
    (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedDamageClosure.Continuing decks r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  have structural := domain.state.live.combat.turn.state.core.structural
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g structural.inventory structural.identities structural.legacy structural.triggers_empty live priority)
  apply InteractionPass.advances_live g actions (ActivatedDamageClosure.Continuing decks) live actual
    (by simpa only [order] using member) (structural.protocol.owner priority) passed
    (by simp [alloc.vec.Vec.length,empty]) ?_
    (fun r valid live => (valid live).1.live.combat.turn.state.core.structural.triggers_empty)
  intro pool zero
  change Game.advance_priority_window (cleared g pool) ⦃ r => ActivatedDamageClosure.Continuing decks r ⦄
  have checked := ActivatedDamageStart.advances decks (cleared g pool)
    (cleared_domain decks g domain live empty pool zero) live phase point empty (cleared_pools g pool zero)
  simpa only [Game.advance_priority_window,cleared,point,ActivatedDamageEntry.entering] using checked

theorem after_first_domain (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedResponseDomain.Domain decks g) (live : g.outcome = none)
    (phase : g.phase = .Damage) (point : g.priority_point = some .AfterFirstDamage)
    (empty : g.stack.val = [])
    (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0) :
    ActivatedResponseDomain.Domain decks {g with priority_point := none} := by
  let r : Game := {g with priority_point := none}
  have protocol : InteractionInvariant.Protocol r := by
    refine ⟨domain.state.live.combat.turn.state.core.structural.protocol.active,?_⟩
    intro priority
    simp [InteractionInvariant.HasPriority,r,phase] at priority
  have state := reset decks g r domain.state.live.combat.turn.state empty rfl rfl rfl rfl protocol
    ⟨domain.state.live.combat.turn.state.geometry.combat,domain.state.live.combat.turn.state.geometry.blockers⟩ mana
  have clock : ActivatedDrawClock.Bounded r := by
    apply ActivatedDrawClock.window g r domain.state.live.combat.turn.clock live rfl (le_refl _)
    simp [point]
  have combat := ActivatedCombatPost.same g r domain.state.live.combat.combat rfl rfl rfl
  have life : ActivatedLifeClock.Bounded r := by
    intro _ player
    simpa only [AdvancedClock.windowCeiling,AdvancedClock.ceiling,AdvancedResolve.seatAt,point,r] using domain.state.live.life live player
  exact ⟨⟨⟨⟨⟨state,clock⟩,combat⟩,life⟩,domain.state.tight⟩,domain.zero⟩

@[step] theorem first_damage (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedResponseDomain.Domain decks g) (live : g.outcome = none)
    (phase : g.phase = .Damage) (point : g.priority_point = some .AfterFirstDamage)
    (first : g.first_damage_step = false)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (passed : g.priority.passed = true)
    (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedDamageClosure.Continuing decks r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  have structural := domain.state.live.combat.turn.state.core.structural
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g structural.inventory structural.identities structural.legacy structural.triggers_empty live priority)
  apply InteractionPass.advances_live g actions (ActivatedDamageClosure.Continuing decks) live actual
    (by simpa only [order] using member) (structural.protocol.owner priority) passed
    (by simp [alloc.vec.Vec.length,empty]) ?_
    (fun r valid live => (valid live).1.live.combat.turn.state.core.structural.triggers_empty)
  intro pool zero
  change Game.advance_priority_window (cleared g pool) ⦃ r => ActivatedDamageClosure.Continuing decks r ⦄
  rw [InteractionBoundaries.after_first_damage (cleared g pool) point]
  have ready := after_first_domain decks (cleared g pool)
    (cleared_domain decks g domain live empty pool zero) live phase point empty (cleared_pools g pool zero)
  exact ActivatedDamageClosure.advance decks _ ready.state live
    (ActivatedAllocations.bounds _ ready.zero) phase rfl (by simp [cleared,first])

#print axioms after_first_domain
#print axioms first_damage
#print axioms cleared_domain
#print axioms blockers
end ActivatedDamagePass
