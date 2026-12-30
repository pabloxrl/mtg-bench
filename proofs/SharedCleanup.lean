import InteractionEffects
import SharedSurvivors
import TriggerDeathRemoval

open Aeneas Aeneas.Std mtg_engine
namespace SharedCleanup

structure Ready (g : Game) : Prop where
  deaths : TriggerDeathRemoval.Ready g
  unique : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val,
    ∀ q ∈ g.seats.val[i.val].board.val, p.id = q.id → p = q
  combat : g.combat.length ≤ 240
  blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240

def Post (g pruned : Game) : Prop :=
  ∃ cleared, TriggerDeathRemoval.Effect g cleared (Array.repeat 240#usize false) ∧
    pruned = {cleared with combat := pruned.combat} ∧
    pruned.combat.val.map TwoDeck.combat = AdvancedSurvivors.entries cleared g.combat.val

theorem removed_bounds (g cleared : Game) (h : Ready g)
    (effect : TriggerDeathRemoval.Effect g cleared (Array.repeat 240#usize false)) :
    (∀ player, (AdvancedSurvivors.board cleared player).length ≤ 240) ∧
    (∀ player, ∀ p ∈ (AdvancedSurvivors.board cleared player).val,
      ∀ q ∈ (AdvancedSurvivors.board cleared player).val, p.id = q.id → p = q) ∧
    cleared.combat = g.combat := by
  obtain ⟨batch,s0,s1,pending,h0,h1,rfl⟩ := effect
  have sub0 := AdvancedDeaths.survivors_sublist (Array.repeat 240#usize false) g.seats.val[0].board.val
  have sub1 := AdvancedDeaths.survivors_sublist (Array.repeat 240#usize false) g.seats.val[1].board.val
  have hb0 : s0.board.val = AdvancedDeaths.survivors (Array.repeat 240#usize false) g.seats.val[0].board.val := h0.2.2.2.2
  have hb1 : s1.board.val = AdvancedDeaths.survivors (Array.repeat 240#usize false) g.seats.val[1].board.val := h1.2.2.2.2
  rw [← hb0] at sub0
  rw [← hb1] at sub1
  refine ⟨?_,?_,rfl⟩
  · intro player
    cases player <;> simp [AdvancedSurvivors.board,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq]
    · exact sub0.length_le.trans (h.deaths.boards 0)
    · exact sub1.length_le.trans (h.deaths.boards 1)
  · intro player
    cases player <;> simp [AdvancedSurvivors.board,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq]
    · intro p hp q hq same
      exact h.unique 0 p (sub0.subset hp) q (sub0.subset hq) same
    · intro p hp q hq same
      exact h.unique 1 p (sub1.subset hp) q (sub1.subset hq) same

/-- Actual death capture/removal and actual combat pruning succeed from their
structural domains, preserving captured snapshots and every noncombat field. -/
theorem cleanup (g : Game) (h : Ready g) :
    ∃ cleared pruned,
      triggers.Game.remove_lethal_with_triggers g (Array.repeat 240#usize false) = .ok cleared ∧
      Game.surviving_combat cleared = .ok pruned ∧ Post g pruned := by
  obtain ⟨cleared,removed,effect⟩ := InteractionEffects.exact_result _ _
    (TriggerDeathRemoval.removes g (Array.repeat 240#usize false) h.deaths.room h.deaths.boards
      h.deaths.graves h.deaths.cards h.deaths.identities h.deaths.toughness)
  obtain ⟨boards,unique,combat⟩ := removed_bounds g cleared h effect
  obtain ⟨pruned,pruning,frame,entries⟩ := InteractionEffects.exact_result _ _
    (SharedSurvivors.retain cleared (by simpa only [combat] using h.combat) boards unique
      (by simpa only [combat] using h.blockers))
  exact ⟨cleared,pruned,removed,pruning,cleared,effect,frame,by simpa only [combat] using entries⟩

#print axioms cleanup
end SharedCleanup
