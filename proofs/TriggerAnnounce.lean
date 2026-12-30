import TriggerTake
import TriggerOrder
import OpeningAPI
import InteractionPriority
open Aeneas Aeneas.Std mtg_engine
namespace TriggerAnnounce

/-- Announcement snapshots the event-time source/program and the placement-time
choices. No source lookup or effect resolution is performed here. -/
def object (entry : triggers.Captured) (targets : Targets) : StackSpell :=
  {ability := some (entry.source.object, entry.program), targets,
   card := entry.source.card, controller := entry.source.controller}

@[step] theorem places (g : Game) (index : Usize) (targets : Targets)
    (actions : alloc.vec.Vec Action)
    (live : g.outcome = none)
    (menu : Game.legal_actions g = .ok actions)
    (legal : Action.PlaceTrigger index targets ∈ actions.val)
    (owner : triggers.Batch.actor g.triggers = .ok (some g.actor))
    (inside : index.val < g.triggers.pending.length)
    (controller : g.triggers.pending.val[index.val].source.controller = g.actor)
    (capacity : g.stack.length < Usize.max) :
    Game.apply g g.actor (.PlaceTrigger index targets) ⦃ r =>
      r.1 = .Ok () ∧ ∃ (batch : triggers.Batch) (stack : alloc.vec.Vec StackSpell),
        batch.active = g.triggers.active ∧
        batch.pending.val = g.triggers.pending.val.eraseIdx index.val ∧
        stack.val = g.stack.val ++ [object g.triggers.pending.val[index.val] targets] ∧
        r.2 = {g with
          triggers := batch, stack := stack,
          actor := (TriggerOrder.owner batch).getD g.active,
          priority := ⟨g.active, g.active, false⟩} ⦄ := by
  unfold Game.apply
  simp only [live, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, OpeningAPI.player_ne, ne_eq, not_true_eq_false,
    decide_false, bind_ok, menu, alloc.vec.Vec.deref]
  rw [OpeningActions.contains_refines]
  simp only [Slice.from_val, legal, decide_true, ↓reduceIte, bind_ok,
    Foundation.player_index_refines]
  step with TriggerTake.selected g.triggers g.actor index owner inside controller as
    ⟨selected, batch, chosen, active, remaining⟩
  rw [chosen]
  simp only [core.option.Option.unwrap, Result.ofOption, bind_ok]
  step as ⟨stack, appended⟩
  rw [InteractionPriority.new_refines]
  simp only [bind_ok, Option.isNone_none, ↓reduceIte]
  step with TriggerOrder.actor batch as ⟨actor, actor_eq⟩
  cases actor <;> simp only [WP.spec_ok]
  all_goals
    refine ⟨True.intro, batch, stack, active, remaining, appended, ?_⟩
    rw [← actor_eq]
    rfl

#print axioms places
/-- A trigger with no complete legal target choice is consumed without adding a
stack object or running any part of its program. The actual menu must authorize
this removal; these premises do not bypass target checking. -/
@[step] theorem removes (g : Game) (index : Usize)
    (actions : alloc.vec.Vec Action)
    (live : g.outcome = none)
    (menu : Game.legal_actions g = .ok actions)
    (legal : Action.RemoveUnplaceableTrigger index ∈ actions.val)
    (owner : triggers.Batch.actor g.triggers = .ok (some g.actor))
    (inside : index.val < g.triggers.pending.length)
    (controller : g.triggers.pending.val[index.val].source.controller = g.actor) :
    Game.apply g g.actor (.RemoveUnplaceableTrigger index) ⦃ r =>
      r.1 = .Ok () ∧ ∃ (batch : triggers.Batch),
        batch.active = g.triggers.active ∧
        batch.pending.val = g.triggers.pending.val.eraseIdx index.val ∧
        r.2 = {g with
          triggers := batch,
          actor := (TriggerOrder.owner batch).getD g.active} ⦄ := by
  unfold Game.apply
  simp only [live, core.option.Option.is_some, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, OpeningAPI.player_ne, ne_eq, not_true_eq_false,
    decide_false, bind_ok, menu, alloc.vec.Vec.deref]
  rw [OpeningActions.contains_refines]
  simp only [Slice.from_val, legal, decide_true, ↓reduceIte, bind_ok,
    Foundation.player_index_refines]
  step with TriggerTake.selected g.triggers g.actor index owner inside controller as
    ⟨selected, batch, chosen, active, remaining⟩
  rw [chosen]
  simp only [core.option.Option.unwrap, Result.ofOption, bind_ok,
    Option.isNone_none, ↓reduceIte]
  step with TriggerOrder.actor batch as ⟨actor, actor_eq⟩
  cases actor <;> simp only [WP.spec_ok]
  all_goals
    refine ⟨True.intro, batch, active, remaining, ?_⟩
    rw [← actor_eq]
    rfl

#print axioms removes

end TriggerAnnounce
