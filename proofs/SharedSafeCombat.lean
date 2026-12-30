import SharedSafeState
import SharedTurnCombat
import SharedCombatLandExclusion
import SharedGlobalDamage

open Aeneas Aeneas.Std mtg_engine
namespace SharedSafeCombat

 theorem transition (decks : Player → cards.Deck) (g r : Game)
    (before : SharedTurnCore.Core decks g) (domain : SharedCombatResolve.Domain g)
    (outside : ∀ player, ∀ p ∈ (AdvancedSurvivors.board g player).val,
      SharedStable.land p = true → AdvancedNoncombat.Outside g p.id)
    (transition : SharedCombatAdvance.Transition g r) (live : g.outcome = none)
    (positive : 1 ≤ g.turn.val) (point : g.priority_point = none) (phase : g.phase = .Damage)
    (snapshot : g.first_damage_step = true → g.early_participants.val ≠ [])
    (empty : g.stack.val = []) (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0) :
    SharedSafeState.Valid decks (SharedActionNormalize.state r) := by
  have resources := SharedExactAdvanceState.preserves decks g r before.toExact domain outside transition
  have f := SharedTurnCombat.fields g r transition
  have spending := SharedPotential.reset decks r resources.inventory resources.resources.1 (by rw [f.1,empty]) (by simpa only [f.2.1] using mana)
  have clock := SharedExactAdvance.preserves decks g r before.toRecipe before.exactBudget domain before.clock point phase snapshot transition
  have turn := (SharedCombatLibrary.advanced g r transition).1
  have bound := ActivatedDrawClock.turn_bound g before.drawClock live
  exact SharedSafeState.actor decks r _ ⟨⟨resources,spending⟩,
    SharedSafeState.clock r clock (by simpa only [turn] using positive) (by simpa only [turn] using (Nat.le_of_lt bound))⟩

@[step] theorem advance (decks : Player → cards.Deck) (g : Game)
    (before : SharedTurnCore.Core decks g) (combat : SharedCombatMembership.Valid g)
    (assigned : SharedAllocations.Valid g) (live : g.outcome = none) (positive : 1 ≤ g.turn.val)
    (point : g.priority_point = none) (phase : g.phase = .Damage)
    (snapshot : g.first_damage_step = true → g.early_participants.val ≠ [])
    (empty : g.stack.val = []) (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0) :
    Game.advance_damage g ⦃ r => SharedSafeState.Valid decks (SharedActionNormalize.state r) ⦄ := by
  have ready := SharedDamageReadiness.ready decks g before combat live positive point assigned
  apply WP.spec_mono (SharedCombatAdvance.advance decks g before.toDefined ready)
  exact fun r h => transition decks g r before ready
    (SharedCombatLandExclusion.outside g before.resources.1 combat) h.1 live positive point phase snapshot empty mana

#print axioms transition
#print axioms advance
end SharedSafeCombat
