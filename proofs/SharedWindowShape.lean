import SharedWindowEffects

open Aeneas Aeneas.Std mtg_engine
namespace SharedWindowShape
open SharedPriorityShape

theorem effect (g r : Game) (action : Action) (h : SharedWindowEffects.Effect g action r) : Same g r := by
  cases action <;> simp only [SharedWindowEffects.Effect] at h
  all_goals try contradiction
  case PlayLand index => exact land g r index h
  case CastPaid index payment => exact cast g r index payment .None h
  case CastTargeted index payment targets => exact cast g r index payment targets h
  case ActivateMana id => exact mana g r id h
  case Activate id payment targets => exact activation g r id payment targets h
  case PlaceTrigger index targets => exact placed g r index targets h
  case RemoveUnplaceableTrigger index => exact removed g r index h
  case Pass =>
    split at h
    · obtain ⟨rest,spell,resolved,top,resolution,state⟩ := h
      have retained := resolver (InteractionStack.popped g rest) resolved spell resolution
      rw [state]
      exact retained
    · rw [h]; rfl

theorem priority (decks : Fin 2 → cards.Deck) (g : Game) (h : SharedGlobal.Live decks g)
    (action : Action) (within : SharedWindowHistory.Within g action) : InteractionInvariant.HasPriority g := by
  rcases within.2 with pending | ordinary
  · by_contra absent
    exact pending (SharedProtocol.empty g.triggers (h.pending absent))
  · exact ordinary.1

theorem retains_priority (g r : Game) (h : Same g r) (before : InteractionInvariant.HasPriority g) :
    InteractionInvariant.HasPriority r := by
  simp only [Same,shape,Prod.mk.injEq] at h
  simpa only [InteractionInvariant.HasPriority,h.2.1,h.2.2.1] using before

@[step] theorem accepted (decks : Fin 2 → cards.Deck) (g : Game) (h : SharedGlobal.Live decks g)
    (live : g.outcome = none) (action : Action) (actions : alloc.vec.Vec Action)
    (menu : Game.legal_actions g = .ok actions) (member : action ∈ actions.val)
    (within : SharedWindowHistory.Within g action) :
    Game.apply g g.actor action ⦃ r => Same g r.2 ∧
      InteractionInvariant.HasPriority r.2 ∧ SharedProgressRank.withPass r.2 < SharedProgressRank.withPass g ⦄ := by
  apply WP.spec_mono (WP.spec_and
    (SharedWindowEffects.accepted decks g h live action actions menu member within)
    (SharedWindowHistory.accepted decks g h live action actions menu member within))
  intro r result
  have same := effect g r.2 action result.1
  exact ⟨same,retains_priority g r.2 same (priority decks g h action within),result.2⟩

#print axioms effect
#print axioms priority
#print axioms retains_priority
#print axioms accepted
end SharedWindowShape
