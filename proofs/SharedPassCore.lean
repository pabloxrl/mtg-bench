import SharedSpendingCore
import SharedResolutionFields
import SharedPass

open Aeneas Aeneas.Std mtg_engine
namespace SharedPassCore

/-- The actual second-pass action resolves the top object, preserves all
resource invariants, then chooses the APNAP decision actor for the new batch. -/
@[step] theorem resolves (decks : Player → cards.Deck) (g : Game)
    (actions : alloc.vec.Vec Action) (before : SharedSpendingCore.Core decks g)
    (protocol : SharedProtocol.Valid g) (priority : InteractionInvariant.HasPriority g)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.Pass ∈ actions.val) (passed : g.priority.passed = true)
    (nonempty : 0 < g.stack.length)
    (combat : g.combat.length ≤ 240) (blockers : ∀ c ∈ g.combat.val, c.blockers.length ≤ 240) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ SharedSpendingCore.Core decks r.2 ∧
      (r.2.outcome = none → SharedProtocol.Valid r.2) ⦄ := by
  have empty := TriggerMenu.ordinary_empty g actions .Pass live menu legal (by simp [TriggerMenu.PlacementChoice])
  have holder := protocol.ordinary (SharedProtocol.empty g.triggers empty) priority
  let Q : Game → Prop := fun r => SharedSpendingCore.Core decks r ∧ r.active = g.active ∧
    r.priority = {g.priority with holder := g.priority.active,passed := false}
  have resolver : ∀ rest spell, rest.val ++ [spell] = g.stack.val →
      Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Q r ⦄ := by
    intro rest spell top
    apply WP.spec_mono (WP.spec_and
      (SharedSpendingCore.resolves decks g rest spell top.symm before combat blockers)
      (SharedResolutionFields.resolves decks g rest spell top.symm before.toObjects before.stable before.lands combat blockers))
    exact fun _ h => ⟨h.1,h.2⟩
  apply WP.spec_mono (SharedPass.resolves g actions Q live menu legal holder passed nonempty resolver)
  rintro r ⟨ok,resolved,⟨core,active,record⟩,state⟩
  rw [state]
  refine ⟨ok,⟨SharedExactFrame.preserves decks resolved (SharedPass.normalized resolved) core.toExact rfl rfl rfl rfl,core.spending⟩,?_⟩
  intro terminal
  have reset : resolved.priority = ⟨resolved.active,resolved.active,false⟩ := by
    rw [record,active,← protocol.active]
  exact SharedPass.protocol resolved reset terminal

#print axioms resolves
end SharedPassCore
