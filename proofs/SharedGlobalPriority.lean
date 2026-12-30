import SharedGlobal
import SharedTurnResolution
import SharedResolverFlow

open Aeneas Aeneas.Std mtg_engine
namespace SharedGlobalPriority
open SharedGlobal

 structure Response (g : Game) : Prop where
  combat : SharedCombatMembership.Valid g
  flow : ActivatedFlow.Valid g
  zero : ActivatedAllocations.Zero g
  priority : InteractionInvariant.HasPriority g

 theorem actor (g : Game) (player : Player) (before : Response g) : Response {g with actor := player} :=
  ⟨SharedCombatExtension.frame g _ before.combat rfl rfl rfl,
    ActivatedFlow.priority_frame g _ before.flow before.priority rfl rfl rfl (fun h => h) rfl rfl,
    before.zero,before.priority⟩

@[step] theorem resolves (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (priority : InteractionInvariant.HasPriority g) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (top : g.stack.val = rest.val ++ [spell]) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Response r ⦄ := by
  have geometry := SharedGlobal.geometry decks g before
  apply WP.spec_mono (WP.spec_and
    (SharedCombatResolverShape.membership (playerDecks decks) g rest spell top before.state.toObjects
      before.state.stable before.state.lands geometry.combat geometry.blockers before.combat)
    (WP.spec_and
      (SharedResolverFlow.resolves (playerDecks decks) g rest spell top before.state.toObjects
        before.state.stable before.state.lands geometry.combat geometry.blockers before.flow (before.zero (Or.inr priority)) priority)
      (SharedLifeResolution.resolves (playerDecks decks) g rest spell top before.state.toObjects
        before.state.stable before.state.lands geometry.combat geometry.blockers)))
  rintro r ⟨combat,⟨flow,zero⟩,life⟩
  have fields := life.shape
  simp only [ActivatedLifeFrames.shape,Prod.mk.injEq] at fields
  exact ⟨combat,flow,zero,by simpa only [InteractionInvariant.HasPriority,fields.2.1,fields.2.2.1] using priority⟩

@[step] theorem passes (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions) (member : Action.Pass ∈ actions.val)
    (passed : g.priority.passed = true) (nonempty : 0 < g.stack.length) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  have empty := TriggerMenu.ordinary_empty g actions .Pass live menu member (by simp [TriggerMenu.PlacementChoice])
  have holder := before.state.protocol.ordinary (SharedProtocol.empty g.triggers empty) priority
  have geometry := SharedGlobal.geometry decks g before
  have controls : Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Response r.2 ⦄ := by
    apply InteractionPass.resolves_actor_stable g actions Response live menu member holder passed nonempty
    · intro rest spell top
      exact resolves decks g before priority rest spell top.symm
    · exact actor
  apply WP.spec_mono (WP.spec_and controls
    (SharedTurnResolution.resolves (playerDecks decks) g actions before.state priority live menu member passed nonempty geometry.combat geometry.blockers))
  rintro r ⟨control,core⟩
  refine ⟨control.1,fun alive => ?_⟩
  exact SharedGlobal.priority decks r.2 (core.2.2.2.2.2 alive) control.2.flow control.2.combat control.2.zero control.2.priority

@[step] theorem waiting (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g)
    (priority : InteractionInvariant.HasPriority g) (live : g.outcome = none)
    (actions : alloc.vec.Vec Action) (menu : Game.legal_actions g = .ok actions) (member : Action.Pass ∈ actions.val)
    (passed : g.priority.passed = false) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  have empty := TriggerMenu.ordinary_empty g actions .Pass live menu member (by simp [TriggerMenu.PlacementChoice])
  have holder := before.state.protocol.ordinary (SharedProtocol.empty g.triggers empty) priority
  have core := SharedTurnCore.waiting (playerDecks decks) g actions before.state priority live menu member passed
  rw [InteractionPass.waiting g actions live menu member holder passed,WP.spec_ok] at core ⊢
  refine ⟨core.1,fun _ => ?_⟩
  exact SharedGlobal.priority decks _ core.2
    (ActivatedFlow.priority_frame g _ before.flow priority rfl rfl rfl (fun h => h) rfl rfl)
    (SharedCombatExtension.frame g _ before.combat rfl rfl rfl) (before.zero (Or.inr priority)) priority

#print axioms resolves
#print axioms passes
#print axioms waiting
end SharedGlobalPriority
