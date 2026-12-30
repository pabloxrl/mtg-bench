import SharedGlobal
import SharedTriggerControl

open Aeneas Aeneas.Std mtg_engine
namespace SharedTriggerSpec
open SharedGlobal

/-- Captured event-time ownership/program and placement-time choices determine
the new stack object. Remaining same-controller triggers stay selectable. -/
def Placed (g : Game) (index : Usize) (targets : Targets) (r : Game) : Prop :=
  ∃ (entry : triggers.Captured) (batch : triggers.Batch) (stack : alloc.vec.Vec StackSpell),
    g.triggers.pending.val[index.val]? = some entry ∧
    batch.active = g.triggers.active ∧
    batch.pending.val = g.triggers.pending.val.eraseIdx index.val ∧
    stack.val = g.stack.val ++ [TriggerAnnounce.object entry targets] ∧
    r = {g with
      triggers := batch
      stack := stack
      actor := (TriggerOrder.owner batch).getD g.active,priority := ⟨g.active,g.active,false⟩}

/-- An unplaceable captured trigger is removed without resolving any effects. -/
def Removed (g : Game) (index : Usize) (r : Game) : Prop :=
  ∃ batch : triggers.Batch,
    batch.active = g.triggers.active ∧
    batch.pending.val = g.triggers.pending.val.eraseIdx index.val ∧
    r = {g with
      triggers := batch
      actor := (TriggerOrder.owner batch).getD g.active}

@[step] theorem places (decks : Fin 2 → cards.Deck) (g : Game) (index : Usize)
    (targets : Targets) (actions : alloc.vec.Vec Action) (before : Live decks g)
    (pending : TriggerOrder.owner g.triggers ≠ none) (live : g.outcome = none)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.PlaceTrigger index targets ∈ actions.val) :
    Game.apply g g.actor (.PlaceTrigger index targets) ⦃ r => Placed g index targets r.2 ⦄ := by
  have owner := SharedProtocol.actor g before.state.protocol pending
  have offered := SharedTriggerMenu.legal (playerDecks decks) g before.state.toState live owner
  rw [menu,WP.spec_ok] at offered
  rcases offered.2 _ legal with impossible | ⟨inside,controller⟩
  · cases impossible
  · apply WP.spec_mono (TriggerAnnounce.places g index targets actions live menu legal owner inside controller
        (SharedPotential.capacity g before.state.spending before.state.events before.state.resources.2.1).2)
    rintro r ⟨ok,batch,stack,active,remaining,pushed,state⟩
    exact ⟨g.triggers.pending.val[index.val],batch,stack,by simp [List.getElem?_eq_getElem inside],active,remaining,pushed,state⟩

@[step] theorem removes (decks : Fin 2 → cards.Deck) (g : Game) (index : Usize)
    (actions : alloc.vec.Vec Action) (before : Live decks g)
    (pending : TriggerOrder.owner g.triggers ≠ none) (live : g.outcome = none)
    (menu : Game.legal_actions g = .ok actions) (legal : Action.RemoveUnplaceableTrigger index ∈ actions.val) :
    Game.apply g g.actor (.RemoveUnplaceableTrigger index) ⦃ r => Removed g index r.2 ⦄ := by
  have owner := SharedProtocol.actor g before.state.protocol pending
  have offered := SharedTriggerMenu.legal (playerDecks decks) g before.state.toState live owner
  rw [menu,WP.spec_ok] at offered
  rcases offered.2 _ legal with impossible | ⟨inside,controller⟩
  · cases impossible
  · apply WP.spec_mono (TriggerAnnounce.removes g index actions live menu legal owner inside controller)
    exact fun r h => h.2

#print axioms places
#print axioms removes
end SharedTriggerSpec
