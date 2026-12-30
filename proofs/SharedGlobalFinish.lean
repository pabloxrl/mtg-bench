import SharedGlobalDeclarations
import SharedPriorityWindows

open Aeneas Aeneas.Std mtg_engine
namespace SharedGlobalFinish
open SharedGlobal

 def opened (g : Game) (window : PriorityPoint) : Game :=
    {g with actor := g.active,priority_point := some window,priority := ⟨g.active,g.active,false⟩}

 theorem preserves (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (live : g.outcome = none) (point : g.priority_point = none)
    (phase : g.phase = .Attack ∨ g.phase = .Block) (window : PriorityPoint)
    (which : window = .AfterAttackers ∨ window = .AfterBlockers)
    (compatible : InteractionControl.Window (opened g window)) : Live decks (opened g window) := by
  have noPriority : ¬ InteractionInvariant.HasPriority g := by
    rcases phase with phase | phase <;> simp [InteractionInvariant.HasPriority,point,phase]
  have pending := before.pending noPriority
  have clock : SharedExactClock.WindowValid (opened g window) := by
    intro player
    have bound := before.state.clock player
    rcases phase with phase | phase <;> rcases which with rfl | rfl <;>
      simpa [SharedExactClock.windowCeiling,SharedExactClock.ceiling,SharedExactClock.allowance,opened,point,phase,AdvancedResolve.seatAt] using bound
  have core : SharedTurnCore.Core (playerDecks decks) (opened g window) := by
    refine ⟨SharedPriorityWindows.reset (playerDecks decks) g _ before.state.toPriority
      (before.flow.stack noPriority) rfl rfl rfl rfl
      (SharedPriorityWindows.no_pending (opened g window) pending rfl rfl) clock (before.flow.mana noPriority),before.state.typed,?_⟩
    exact ActivatedDrawClock.window g _ before.state.drawClock live rfl (le_refl _) (by simp [point])
  have flow : ActivatedFlow.Valid (opened g window) := by
    apply ActivatedFlowWindows.priority_valid
    · simp [InteractionInvariant.HasPriority,opened]
    · exact compatible
    · exact before.flow.positive
    · rcases phase with phase | phase <;> simp [ActivatedFlow.Quiet,opened,phase]
    · exact before.flow.snapshot
  exact SharedGlobal.priority decks _ core flow
    (SharedCombatExtension.frame g _ before.combat rfl rfl rfl)
    (before.zero (Or.inl (by rcases phase with phase | phase <;> simp [phase])))
    (by simp [InteractionInvariant.HasPriority,opened])

@[step] theorem attacks (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (live : g.outcome = none) (phase : g.phase = .Attack) (point : g.priority_point = none) :
    Game.apply g g.actor .FinishAttacks ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  have geometry := SharedGlobal.geometry decks g before
  have pending := before.pending (by simp [InteractionInvariant.HasPriority,point,phase])
  have domain := SharedAttackCore.domain (playerDecks decks) g before.state live phase point geometry.combat pending
  apply WP.spec_mono (SharedAttackAPI.finish_attacks g domain)
  rintro r ⟨ok,state⟩
  refine ⟨ok,fun _ => ?_⟩
  rw [state]
  exact preserves decks g before live point (Or.inl phase) .AfterAttackers (Or.inl rfl)
    (by simp [InteractionControl.Window,opened,phase])

@[step] theorem blocks (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (live : g.outcome = none) (phase : g.phase = .Block) (point : g.priority_point = none) :
    Game.apply g g.actor .FinishBlocks ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  apply WP.spec_mono (SharedBlockAPI.finish_blocks g (SharedGlobalDeclarations.blockDomain decks g before live phase point))
  rintro r ⟨ok,state⟩
  refine ⟨ok,fun _ => ?_⟩
  rw [state]
  exact preserves decks g before live point (Or.inr phase) .AfterBlockers (Or.inr rfl)
    (by simp [InteractionControl.Window,opened,phase])

#print axioms preserves
#print axioms attacks
#print axioms blocks
end SharedGlobalFinish
