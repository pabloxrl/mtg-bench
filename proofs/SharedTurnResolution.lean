import SharedTurnCore

open Aeneas Aeneas.Std mtg_engine
namespace SharedTurnResolution

/-- Resolving the top entry keeps the combined live invariant even if its
source has disappeared. Terminal results retain resources, typing and clocks. -/
@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (actions : alloc.vec.Vec Action) (before : SharedTurnCore.Core decks g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.Pass ∈ actions.val)
    (passed : g.priority.passed = true) (nonempty : 0 < g.stack.length)
    (combat : g.combat.length ≤ 240) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ SharedSpendingCore.Core decks r.2 ∧
      SharedExactClock.WindowValid r.2 ∧ SharedBoardTypeFrames.Valid r.2 ∧
      ActivatedDrawClock.Bounded r.2 ∧ (r.2.outcome = none → SharedTurnCore.Core decks r.2) ⦄ := by
  have empty := TriggerMenu.ordinary_empty g actions .Pass live menu legal
    (by simp [TriggerMenu.PlacementChoice])
  have holder := before.protocol.ordinary (SharedProtocol.empty g.triggers empty) priority
  have types : Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ SharedBoardTypeFrames.Valid r.2 ⦄ := by
    apply InteractionPass.resolves_actor_stable g actions SharedBoardTypeFrames.Valid live menu legal holder passed nonempty
    · intro rest spell top
      exact SharedBoardTypeResolver.resolves decks g rest spell top.symm before.toObjects
        before.typed before.stable before.lands combat blockers
    · exact fun _ _ h => h
  have clock : Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedDrawClock.Bounded r.2 ⦄ := by
    apply InteractionPass.resolves_actor_stable g actions ActivatedDrawClock.Bounded live menu legal holder passed nonempty
    · intro rest spell top
      exact SharedLibraryResolution.clock decks g rest spell top.symm before.toState before.drawClock live combat blockers
    · exact fun _ _ h => h
  apply WP.spec_mono (WP.spec_and
    (SharedPriorityCore.resolves decks g actions before.toPriority priority live menu legal passed nonempty combat blockers)
    (WP.spec_and types clock))
  rintro r ⟨core,types,clock⟩
  exact ⟨core.1,core.2.1,core.2.2.1,types.2,clock.2,fun alive => ⟨core.2.2.2 alive,types.2,clock.2⟩⟩

#print axioms resolves
end SharedTurnResolution
