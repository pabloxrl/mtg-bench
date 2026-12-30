import TriggerOrder
import TriggerAnnounce
import InteractionInvariant

open Aeneas Aeneas.Std mtg_engine
namespace SharedProtocol
noncomputable section

/-- Pending APNAP choices interrupt ordinary priority. A controller ordering
its captured triggers need not be the priority holder. -/
structure Valid (g : Game) : Prop where
  active : g.priority.active = g.active
  pending : TriggerOrder.owner g.triggers ≠ none → g.priority = ⟨g.active,g.active,false⟩
  triggerActor : ∀ p, TriggerOrder.owner g.triggers = some p → g.actor = p
  ordinary : TriggerOrder.owner g.triggers = none → InteractionInvariant.HasPriority g → g.priority.holder = g.actor

theorem empty (batch : triggers.Batch) (h : batch.pending.val = []) : TriggerOrder.owner batch = none := by
  simp [TriggerOrder.owner,h]

theorem opening (decks : Fin 2 → cards.Deck) (g : Game) (h : OpeningInvariant.Inv decks g) : Valid g := by
  have noTriggers := empty g.triggers h.triggers_empty
  have old := InteractionInvariant.opening decks g h
  exact ⟨old.active,fun impossible => False.elim (impossible noTriggers),
    fun p present => False.elim (by rw [noTriggers] at present; contradiction),fun _ => old.owner⟩

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Valid g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  exact fun g h => opening (OpeningRound.get decks) g h

theorem actor (g : Game) (h : Valid g) (pending : TriggerOrder.owner g.triggers ≠ none) :
    triggers.Batch.actor g.triggers = .ok (some g.actor) := by
  obtain ⟨result,actual,model⟩ := InteractionEffects.exact_result _ _ (TriggerOrder.actor g.triggers)
  cases owner : TriggerOrder.owner g.triggers with
  | none => contradiction
  | some p =>
    rw [h.triggerActor p owner,actual,model,owner]

theorem ordinary (g : Game) (h : Valid g) (empty : TriggerOrder.owner g.triggers = none) :
    InteractionInvariant.Protocol g := ⟨h.active,h.ordinary empty⟩

theorem placed (g : Game) (batch : triggers.Batch) (stack : alloc.vec.Vec StackSpell) :
    Valid {g with
      triggers := batch, stack := stack,
      actor := (TriggerOrder.owner batch).getD g.active,priority := ⟨g.active,g.active,false⟩} := by
  refine ⟨rfl,fun _ => rfl,?_,?_⟩
  · intro p present
    simp only at present
    simp [present]
  · intro absent _
    simp only at absent
    simp [absent]

theorem removed (g : Game) (batch : triggers.Batch) (h : Valid g)
    (pending : TriggerOrder.owner g.triggers ≠ none) :
    Valid {g with triggers := batch,actor := (TriggerOrder.owner batch).getD g.active} := by
  have reset := h.pending pending
  refine ⟨h.active,fun _ => reset,?_,?_⟩
  · intro p present
    simp only at present
    simp [present]
  · intro absent _
    simp only at absent
    simp [absent,reset]

@[step] theorem places (g : Game) (index : Usize) (targets : Targets) (actions : alloc.vec.Vec Action)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.PlaceTrigger index targets ∈ actions.val)
    (owner : triggers.Batch.actor g.triggers = .ok (some g.actor))
    (inside : index.val < g.triggers.pending.length)
    (controller : g.triggers.pending.val[index.val].source.controller = g.actor)
    (capacity : g.stack.length < Usize.max) :
    Game.apply g g.actor (.PlaceTrigger index targets) ⦃ r => r.1 = .Ok () ∧ Valid r.2 ⦄ := by
  apply WP.spec_mono (TriggerAnnounce.places g index targets actions live menu legal owner inside controller capacity)
  rintro r ⟨ok,batch,stack,active,remaining,pushed,state⟩
  rw [state]
  exact ⟨ok,placed g batch stack⟩

@[step] theorem removes (g : Game) (index : Usize) (actions : alloc.vec.Vec Action)
    (before : Valid g) (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.RemoveUnplaceableTrigger index ∈ actions.val)
    (owner : triggers.Batch.actor g.triggers = .ok (some g.actor))
    (inside : index.val < g.triggers.pending.length)
    (controller : g.triggers.pending.val[index.val].source.controller = g.actor) :
    Game.apply g g.actor (.RemoveUnplaceableTrigger index) ⦃ r => r.1 = .Ok () ∧ Valid r.2 ⦄ := by
  have model := TriggerOrder.actor g.triggers
  rw [owner,WP.spec_ok] at model
  have pending : TriggerOrder.owner g.triggers ≠ none := by rw [← model]; simp
  apply WP.spec_mono (TriggerAnnounce.removes g index actions live menu legal owner inside controller)
  rintro r ⟨ok,batch,active,remaining,state⟩
  rw [state]
  exact ⟨ok,removed g batch before pending⟩

#print axioms initialized
#print axioms actor
#print axioms places
#print axioms removes
end
end SharedProtocol
