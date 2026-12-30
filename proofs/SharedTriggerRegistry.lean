import TriggerInitialization
import TriggerAnnounce
import TriggerDeathRemoval
import SharedTemporaryProgram

open Aeneas Aeneas.Std mtg_engine
namespace SharedTriggerRegistry

/-- Source provenance is checked at capture, independently of whether that
source still exists when its stack object resolves. -/
def Captured (entry : triggers.Captured) : Prop :=
  entry.source.card.val < 60 ∧ ∃ ability : triggers.Ability,
    (Mana.facts entry.source.card).ability = .Triggered ability ∧
    ability.event = entry.event ∧ ability.program = entry.program

def Pending (g : Game) : Prop := ∀ entry ∈ g.triggers.pending.val, Captured entry

theorem emitted (card : cards.Card) (registered : card.val < 60)
    (controller : Player) (object : U8) (event : triggers.EventKind) :
    ∀ entry ∈ TriggerEventEffect.emitted card controller object event, Captured entry := by
  intro entry member
  unfold TriggerEventEffect.emitted at member
  cases definition : (Mana.facts card).ability <;> simp only [definition] at member
  all_goals try simp at member
  case Triggered ability =>
    obtain ⟨matching,rfl⟩ := member
    refine ⟨registered,ability,definition,?_,rfl⟩
    cases source : ability.event <;> cases event <;>
      simp_all [TriggerEventEffect.same]

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Pending g ⦄ := by
  apply WP.spec_mono (TriggerInitialization.initialized seed decks)
  intro g h entry member
  simp [h.1] at member

@[step] theorem capture (g : Game) (controller : Player) (object : U8)
    (card : cards.Card) (event : triggers.EventKind) (registered : card.val < 60)
    (room : g.triggers.pending.length < Usize.max) (before : Pending g) :
    triggers.Game.capture_trigger g controller object card event ⦃ r => Pending r ⦄ := by
  apply WP.spec_mono (TriggerEventEffect.capture g controller object card event registered room)
  rintro r ⟨batch,rfl,pending,_⟩ entry member
  rw [pending] at member
  exact (List.mem_append.mp member).elim (before entry)
    (emitted card registered controller object event entry)

theorem deaths (dt : Array Bool 240#usize) (controller : Player) (ps : List Permanent)
    (registered : ∀ p ∈ ps, p.card.val < 60) :
    ∀ entry ∈ TriggerDeathScan.entries dt controller ps, Captured entry := by
  intro entry member
  obtain ⟨p,hp,member⟩ := List.mem_flatMap.mp member
  unfold TriggerDeathStep.entries at member
  split at member
  · exact emitted p.card (registered p hp) controller p.id .Dies entry member
  · simp at member

theorem removal (g after : Game) (dt : Array Bool 240#usize)
    (effect : TriggerDeathRemoval.Effect g after dt) (before : Pending g)
    (registered : ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.card.val < 60) :
    Pending after := by
  obtain ⟨batch,s0,s1,pending,h0,h1,rfl⟩ := effect
  intro entry member
  rw [pending] at member
  rcases List.mem_append.mp member with member | member
  · rcases List.mem_append.mp member with old | added
    · exact before entry old
    · exact deaths dt .One _ (registered 0) entry added
  · exact deaths dt .Two _ (registered 1) entry member

theorem safe (entry : triggers.Captured) (registered : Captured entry) :
    SharedTemporaryProgram.Safe entry.program ∧ SharedTemporaryProgram.charge entry.program = 0 := by
  obtain ⟨card,ability,definition,event,program⟩ := registered
  rw [← program]
  exact SharedTemporaryProgram.trigger_catalog entry.source.card card ability definition

@[step] theorem places (g : Game) (index : Usize) (targets : Targets)
    (actions : alloc.vec.Vec Action) (before : Pending g)
    (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.PlaceTrigger index targets ∈ actions.val)
    (owner : triggers.Batch.actor g.triggers = .ok (some g.actor))
    (inside : index.val < g.triggers.pending.length)
    (controller : g.triggers.pending.val[index.val].source.controller = g.actor)
    (capacity : g.stack.length < Usize.max) :
    Game.apply g g.actor (.PlaceTrigger index targets) ⦃ r =>
      r.1 = .Ok () ∧ Pending r.2 ∧
      r.2.stack.val = g.stack.val ++ [TriggerAnnounce.object g.triggers.pending.val[index.val] targets] ∧
      Captured g.triggers.pending.val[index.val] ⦄ := by
  apply WP.spec_mono (TriggerAnnounce.places g index targets actions live menu legal owner inside controller capacity)
  rintro r ⟨ok,batch,stack,active,pending,pushed,state⟩
  refine ⟨ok,?_,?_,before _ (List.getElem_mem _)⟩
  · rw [state]
    intro entry member
    rw [pending] at member
    exact before entry ((List.eraseIdx_sublist _ _).subset member)
  · rw [state]
    exact pushed

@[step] theorem removes (g : Game) (index : Usize) (actions : alloc.vec.Vec Action)
    (before : Pending g) (live : g.outcome = none) (menu : Game.legal_actions g = .ok actions)
    (legal : Action.RemoveUnplaceableTrigger index ∈ actions.val)
    (owner : triggers.Batch.actor g.triggers = .ok (some g.actor))
    (inside : index.val < g.triggers.pending.length)
    (controller : g.triggers.pending.val[index.val].source.controller = g.actor) :
    Game.apply g g.actor (.RemoveUnplaceableTrigger index) ⦃ r => r.1 = .Ok () ∧ Pending r.2 ⦄ := by
  apply WP.spec_mono (TriggerAnnounce.removes g index actions live menu legal owner inside controller)
  rintro r ⟨ok,batch,active,pending,state⟩
  refine ⟨ok,?_⟩
  rw [state]
  intro entry member
  rw [pending] at member
  exact before entry ((List.eraseIdx_sublist _ _).subset member)

#print axioms places
#print axioms removes
#print axioms initialized
#print axioms capture
#print axioms removal
#print axioms safe
end SharedTriggerRegistry
