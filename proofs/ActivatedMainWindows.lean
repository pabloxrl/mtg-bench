import ActivatedWindowExtras

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedMainWindows
open ActivatedWindowFrames ActivatedWindowExtras

@[step] theorem main_extras (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedResponseDomain.Domain decks g) (live : g.outcome = none)
    (phase : g.phase = .Main1 ∨ g.phase = .Main2) (point : g.priority_point = none)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (passed : g.priority.passed = true)
    (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Extras r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := Or.inr phase
  have structural := domain.state.live.combat.turn.state.core.structural
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g structural.inventory structural.identities structural.legacy structural.triggers_empty live priority)
  apply InteractionPass.advances_actor_stable g actions Extras live actual
    (by simpa only [order] using member) (structural.protocol.owner priority) passed
    (by simp [alloc.vec.Vec.length,empty]) ?_
    (fun r player valid => ⟨ActivatedCombatPost.same r {r with actor := player}
      valid.combat rfl rfl rfl,valid.life,valid.tight,valid.zero⟩)
  intro pool zero
  change Game.advance_priority_window (cleared g pool) ⦃ r => Extras r ⦄
  rcases phase with phase | phase
  · rw [InteractionBoundaries.main_one (cleared g pool) point phase,WP.spec_ok]
    apply framed decks g _ domain live
    · rfl
    · rfl
    · exact Or.inl rfl
    · simp [AdvancedClock.windowCeiling,AdvancedClock.ceiling,AdvancedClock.allowance,cleared,point,phase]
  · rw [InteractionBoundaries.main_two (cleared g pool) point phase,WP.spec_ok]
    apply framed decks g _ domain live
    · rfl
    · rfl
    · exact Or.inl rfl
    · simp [AdvancedClock.windowCeiling,AdvancedClock.ceiling,AdvancedClock.allowance,cleared,point,phase]

@[step] theorem main (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedResponseDomain.Domain decks g) (live : g.outcome = none)
    (phase : g.phase = .Main1 ∨ g.phase = .Main2) (point : g.priority_point = none)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (passed : g.priority.passed = true)
    (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedResponseDomain.Domain decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (ActivatedTurnWindows.main decks g domain.state.live.combat.turn live phase point member passed empty)
    (main_extras decks g domain live phase point member passed empty))
  exact fun r h => ⟨h.1.1,combine decks r.2 h.1.2 h.2.2⟩

@[step] theorem attackers_extras (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedResponseDomain.Domain decks g) (live : g.outcome = none)
    (phase : g.phase = .Attack) (point : g.priority_point = some .AfterAttackers)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (passed : g.priority.passed = true)
    (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Extras r.2 ⦄ := by
  have priority : InteractionInvariant.HasPriority g := by simp [InteractionInvariant.HasPriority,point]
  have structural := domain.state.live.combat.turn.state.core.structural
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory decks g structural.inventory structural.identities structural.legacy structural.triggers_empty live priority)
  apply InteractionPass.advances_actor_stable g actions Extras live actual
    (by simpa only [order] using member) (structural.protocol.owner priority) passed
    (by simp [alloc.vec.Vec.length,empty]) ?_
    (fun r player valid => ⟨ActivatedCombatPost.same r {r with actor := player}
      valid.combat rfl rfl rfl,valid.life,valid.tight,valid.zero⟩)
  intro pool zero
  change Game.advance_priority_window (cleared g pool) ⦃ r => Extras r ⦄
  by_cases combat : g.combat.length = 0
  · rw [InteractionBoundaries.no_attackers (cleared g pool) point combat,WP.spec_ok]
    apply framed decks g _ domain live
    · rfl
    · rfl
    · exact Or.inl rfl
    · simp [AdvancedClock.windowCeiling,AdvancedClock.ceiling,AdvancedClock.allowance,cleared,point,phase]
  · rw [InteractionBoundaries.blockers (cleared g pool) point combat,WP.spec_ok]
    apply framed decks g _ domain live
    · rfl
    · rfl
    · exact Or.inl rfl
    · simp [AdvancedClock.windowCeiling,AdvancedClock.ceiling,AdvancedClock.allowance,cleared,point,phase]

@[step] theorem attackers (decks : Player → cards.Deck) (g : Game)
    (domain : ActivatedResponseDomain.Domain decks g) (live : g.outcome = none)
    (phase : g.phase = .Attack) (point : g.priority_point = some .AfterAttackers)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (passed : g.priority.passed = true)
    (empty : g.stack.val = []) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedResponseDomain.Domain decks r.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (ActivatedTurnWindows.attackers decks g domain.state.live.combat.turn live point member passed empty)
    (attackers_extras decks g domain live phase point member passed empty))
  exact fun r h => ⟨h.1.1,combine decks r.2 h.1.2 h.2.2⟩

#print axioms main
#print axioms attackers
end ActivatedMainWindows
