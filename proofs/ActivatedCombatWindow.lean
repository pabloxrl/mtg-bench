import ActivatedCombatState

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedCombatWindow
open AdvancedResolve InteractionCombatAdvance

theorem window (decks : Player → cards.Deck) (g resolved pruned : Game) (point : PriorityPoint)
    (domain : ActivatedTightPriority.Domain decks g) (live : g.outcome = none)
    (noPoint : g.priority_point = none) (effect : Effect g resolved)
    (frame : pruned = {AdvancedClock.nextStep resolved with combat := pruned.combat})
    (shape : pruned.combat.val.map TwoDeck.combat =
      AdvancedSurvivors.entries (AdvancedClock.nextStep resolved) resolved.combat.val)
    (life : InteractionCombatClock.Valid (opened pruned point)) :
    ActivatedResponseDomain.Domain decks (opened pruned point) := by
  let r := opened pruned point
  have turn := ActivatedCombatState.turn decks g resolved domain live effect
  have effectFrame := AdvancedEffectFacts.frame effect
  have seats : r.seats = resolved.seats := by change pruned.seats = resolved.seats; rw [frame]; rfl 
  have active : r.active = g.active := by change pruned.active = g.active; rw [frame]; change resolved.active = g.active; rw [effectFrame]
  have combat : resolved.combat = g.combat := by rw [effectFrame]
  have retained : SpellObjects.Retained g r := by
    simpa only [SpellObjects.Retained,seats] using ActivatedCombatState.retained g resolved effect
  have entryFrame : AdvancedSurvivors.entries r g.combat.val =
      AdvancedSurvivors.entries (AdvancedClock.nextStep resolved) resolved.combat.val := by
    rw [combat]
    exact ActivatedCombatPost.entries_frame (AdvancedClock.nextStep resolved) r g.combat.val seats
      (by change pruned.active = resolved.active; rw [frame]; rfl)
  have shapeR : r.combat.val.map TwoDeck.combat = AdvancedSurvivors.entries r g.combat.val := by
    rw [entryFrame]
    exact shape
  have membership := ActivatedCombatMembership.pruned g r domain.live.combat.combat
    domain.live.combat.turn.state.core.structural.identities retained active shapeR
  have geometry := ActivatedGeometry.pruned g r domain.live.combat.turn.state.geometry r shapeR
  have core : ActivatedInvariant.Domain decks r := by
    have before := turn.state.core
    have state : r = opened {AdvancedClock.nextStep resolved with combat := pruned.combat} point := by
      change opened pruned point = _
      rw [frame]
    rw [state]
    refine ⟨⟨before.structural.inventory,?_,before.structural.allocation,
      before.structural.payload,⟨rfl,fun _ => rfl⟩,before.structural.triggers_empty,before.structural.legacy⟩,before.bounds,before.potential,?_,before.plain⟩
    · exact ⟨before.structural.identities.below,before.structural.identities.unique⟩
    · exact ⟨before.resource.nonnegative,before.resource.power,before.resource.toughness⟩
  have clock : ActivatedDrawClock.Bounded r := by
    intro outcome
    have sameOutcome : resolved.outcome = none := by
      change pruned.outcome = none at outcome
      rw [frame] at outcome
      exact outcome
    have bound := turn.clock sameOutcome
    have pointBefore : resolved.priority_point = none := by rw [effectFrame]; exact noPoint
    simp [ActivatedDrawClock.allowance,pointBefore] at bound
    change ActivatedDrawClock.libraries r + r.turn.val ≤ _
    have libraries : ActivatedDrawClock.libraries r = ActivatedDrawClock.libraries resolved := by
      simp only [ActivatedDrawClock.libraries,seats]
    have sameTurn : r.turn = resolved.turn := by change pruned.turn = resolved.turn; rw [frame]; rfl
    rw [libraries,sameTurn]
    omega
  have tight : ActivatedTightDamage.Tight r := by
    simpa only [ActivatedTightDamage.Tight,seats] using ActivatedCombatDamage.tight decks g resolved domain effect
  exact ⟨⟨⟨⟨⟨⟨core,geometry⟩,clock⟩,membership⟩,fun _ => life⟩,tight⟩,
    ActivatedAllocations.pruned r r g.combat.val shapeR⟩

#print axioms window
end ActivatedCombatWindow
