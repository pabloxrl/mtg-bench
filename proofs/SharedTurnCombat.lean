import SharedExactAdvanceState
import SharedExactAdvance
import SharedCombatLibrary
import SharedTurnCore
import SharedBoardTypeCombat
import SharedActionNormalize

open Aeneas Aeneas.Std mtg_engine
namespace SharedTurnCombat
open SharedCombatAdvance

 theorem types (g r : Game) (before : SharedBoardTypeFrames.Valid g)
    (transition : Transition g r) : SharedBoardTypeFrames.Valid r := by
  cases transition with
  | pending i next => exact before
  | terminal resolved next effect over => exact SharedBoardTypeCombat.preserves g resolved effect before
  | normal resolved pruned next effect live normal frame retained =>
    rw [frame]
    exact SharedBoardTypeCombat.preserves g resolved effect before
  | early resolved pruned next effect live first frame retained =>
    rw [frame]
    exact SharedBoardTypeCombat.preserves g resolved effect before

 theorem fields (g r : Game) (transition : Transition g r) :
    r.stack = g.stack ∧ r.mana = g.mana ∧
      (g.priority = ⟨g.active,g.active,false⟩ → r.priority = ⟨r.active,r.active,false⟩) := by
  have effectFields (resolved : Game) (effect : SharedCombatResolve.Effect g resolved) :
      resolved.stack = g.stack ∧ resolved.mana = g.mana ∧
      resolved.active = g.active ∧ resolved.priority = g.priority := by
    obtain ⟨ledger,al,dl,m0,m1,cleared,_,_,_,_,_,removed,state⟩ := effect
    obtain ⟨batch,s0,s1,pending,h0,h1,frame⟩ := removed
    rw [state]
    split_ifs <;> rw [frame] <;> exact ⟨rfl,rfl,rfl,rfl⟩
  cases transition with
  | pending i next => exact ⟨rfl,rfl,id⟩
  | terminal resolved next effect over =>
    have f := effectFields resolved effect
    exact ⟨f.1,f.2.1,by simpa only [finished,f.2.2.1,f.2.2.2] using (id : g.priority = ⟨g.active,g.active,false⟩ → g.priority = ⟨g.active,g.active,false⟩)⟩
  | normal resolved pruned next effect live normal frame retained =>
    have f := effectFields resolved effect
    rw [frame]
    exact ⟨f.1,f.2.1,fun _ => rfl⟩
  | early resolved pruned next effect live first frame retained =>
    have f := effectFields resolved effect
    rw [frame]
    exact ⟨f.1,f.2.1,fun _ => rfl⟩

 theorem normalized (decks : Player → cards.Deck) (g r : Game)
    (before : SharedTurnCore.Core decks g) (domain : SharedCombatResolve.Domain g)
    (outside : ∀ player, ∀ p ∈ (AdvancedSurvivors.board g player).val,
      SharedStable.land p = true → AdvancedNoncombat.Outside g p.id)
    (transition : Transition g r) (live : g.outcome = none) (afterLive : r.outcome = none)
    (point : g.priority_point = none) (phase : g.phase = .Damage)
    (snapshot : g.first_damage_step = true → g.early_participants.val ≠ [])
    (empty : g.stack.val = []) (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0)
    (reset : g.priority = ⟨g.active,g.active,false⟩) :
    SharedTurnCore.Core decks (SharedPass.normalized r) := by
  have resources := SharedExactAdvanceState.preserves decks g r before.toExact domain outside transition
  have f := fields g r transition
  have spending := SharedPotential.reset decks r resources.inventory resources.resources.1 (by rw [f.1,empty]) (by simpa only [f.2.1] using mana)
  have clock := SharedExactAdvance.preserves decks g r before.toRecipe before.exactBudget domain before.clock point phase snapshot transition
  refine ⟨⟨⟨SharedExactFrame.preserves decks r _ resources rfl rfl rfl rfl,spending⟩,
    SharedPass.protocol r (f.2.2 reset) afterLive,clock⟩,types g r before.typed transition,?_⟩
  exact SharedCombatLibrary.clock g r transition before.drawClock live point

theorem actor (g r : Game) (transition : Transition g r) (active : g.actor = g.active) : r.actor = r.active := by
  cases transition with
  | pending i next => exact active
  | terminal resolved next effect over => rfl
  | normal resolved pruned next effect live normal frame retained => rfl
  | early resolved pruned next effect live first frame retained => rfl

@[step] theorem advance (decks : Player → cards.Deck) (g : Game)
    (before : SharedTurnCore.Core decks g) (domain : SharedCombatResolve.Domain g)
    (outside : ∀ player, ∀ p ∈ (AdvancedSurvivors.board g player).val,
      SharedStable.land p = true → AdvancedNoncombat.Outside g p.id)
    (live : g.outcome = none) (point : g.priority_point = none) (phase : g.phase = .Damage)
    (snapshot : g.first_damage_step = true → g.early_participants.val ≠ [])
    (empty : g.stack.val = []) (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0)
    (reset : g.priority = ⟨g.active,g.active,false⟩) (active : g.actor = g.active) :
    Game.advance_damage g ⦃ r => Transition g r ∧
      (r.outcome = none → SharedTurnCore.Core decks (SharedActionNormalize.state r)) ⦄ := by
  apply WP.spec_mono (SharedCombatAdvance.advance decks g before.toDefined domain)
  rintro r ⟨transition,resources⟩
  refine ⟨transition,?_⟩
  intro alive
  rw [SharedActionNormalize.active r (actor g r transition active)]
  exact normalized decks g r before domain outside transition live alive point phase snapshot empty mana reset

#print axioms advance

#print axioms types
#print axioms fields
#print axioms normalized
end SharedTurnCombat
