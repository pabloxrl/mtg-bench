import SharedSourcePrograms
import SharedTriggerRegistry
import OpeningInvariant

open Aeneas Aeneas.Std mtg_engine
namespace SharedPayload

def Object (spell : StackSpell) : Prop := spell.card.val < 60 ∧
  ∀ source program, spell.ability = some (source,program) → SharedSourcePrograms.AbilitySource spell.card program

def Supported (stack : List StackSpell) : Prop := ∀ spell ∈ stack, Object spell

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Supported g.stack.val ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  intro g h spell member
  simp [h.stack] at member

theorem ordinary (spell : StackSpell) (registered : spell.card.val < 60)
    (payload : spell.ability = none) : Object spell := by
  refine ⟨registered,?_⟩
  intro source program present
  simp [payload] at present

theorem captured (entry : triggers.Captured) (targets : Targets)
    (registered : SharedTriggerRegistry.Captured entry) : Object (TriggerAnnounce.object entry targets) := by
  obtain ⟨card,ability,definition,event,program⟩ := registered
  refine ⟨card,?_⟩
  intro source p payload
  have same : p = entry.program := by
    simp only [TriggerAnnounce.object,Option.some.injEq,Prod.mk.injEq] at payload
    exact payload.2.symm
  rw [same]
  exact Or.inl ⟨ability,definition,program⟩

theorem append (stack : List StackSpell) (spell : StackSpell)
    (before : Supported stack) (object : Object spell) : Supported (stack ++ [spell]) := by
  intro entry member
  rcases List.mem_append.mp member with old | added
  · exact before entry old
  · simpa only [List.mem_singleton.mp added] using object

theorem popped (stack rest : List StackSpell) (spell : StackSpell)
    (before : Supported stack) (same : stack = rest ++ [spell]) : Supported rest := by
  intro entry member
  exact before entry (by rw [same]; exact List.mem_append_left _ member)

@[step] theorem places (g : Game) (index : Usize) (targets : Targets)
    (actions : alloc.vec.Vec Action) (before : Supported g.stack.val)
    (pending : SharedTriggerRegistry.Pending g)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.PlaceTrigger index targets ∈ actions.val)
    (owner : triggers.Batch.actor g.triggers = .ok (some g.actor))
    (inside : index.val < g.triggers.pending.length)
    (controller : g.triggers.pending.val[index.val].source.controller = g.actor)
    (capacity : g.stack.length < Usize.max) :
    Game.apply g g.actor (.PlaceTrigger index targets) ⦃ r =>
      r.1 = .Ok () ∧ Supported r.2.stack.val ∧ SharedTriggerRegistry.Pending r.2 ⦄ := by
  apply WP.spec_mono (SharedTriggerRegistry.places g index targets actions pending
    live menu legal owner inside controller capacity)
  rintro r ⟨ok,remaining,pushed,selected⟩
  refine ⟨ok,?_,remaining⟩
  rw [pushed]
  exact append _ _ before (captured _ targets selected)

#print axioms initialized
#print axioms captured
#print axioms places
end SharedPayload
