import SharedOpeningCore
import SharedAssignmentCore
import SharedDeclarationControl
import ActivatedDamageResponse

open Aeneas Aeneas.Std mtg_engine
namespace SharedGlobal

abbrev playerDecks (decks : Fin 2 → cards.Deck) := fun p => decks (OpeningTransition.actorFin p)

/-- The shared live contract keeps resource bounds, object references and
turn control together. Pending trigger choices occur only at priority. -/
structure Live (decks : Fin 2 → cards.Deck) (g : Game) : Prop where
  state : SharedTurnCore.Core (playerDecks decks) g
  flow : ActivatedFlow.Valid g
  combat : SharedCombatMembership.Valid g
  allocations : SharedAllocations.Valid g
  zero : ActivatedDamageResponse.Required g → ActivatedAllocations.Zero g
  pending : ¬ InteractionInvariant.HasPriority g → g.triggers.pending.val = []
  opening : g.phase = .Mulligan ∨ g.phase = .Bottom → OpeningInvariant.Inv decks g

 def Inv (decks : Fin 2 → cards.Deck) (g : Game) : Prop := g.outcome = none → Live decks g

 theorem opening (decks : Fin 2 → cards.Deck) (g : Game) (h : OpeningInvariant.Inv decks g) : Live decks g := by
  have combat := SharedCombatMembership.empty g h.combat
  have zero := ActivatedAllocations.empty g h.combat
  exact ⟨SharedOpeningCore.core decks g h,ActivatedFlow.opening decks g h,combat,
    SharedAllocations.zero g combat zero,fun _ => zero,fun _ => h.triggers_empty,fun _ => h⟩

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Inv (OpeningRound.get decks) g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  exact fun g h _ => opening (OpeningRound.get decks) g h

 theorem priority (decks : Fin 2 → cards.Deck) (g : Game)
    (core : SharedTurnCore.Core (playerDecks decks) g) (flow : ActivatedFlow.Valid g)
    (combat : SharedCombatMembership.Valid g) (zero : ActivatedAllocations.Zero g)
    (priority : InteractionInvariant.HasPriority g) : Live decks g := by
  have phase := InteractionControl.priority_phase flow.compatible.window priority
  refine ⟨core,flow,combat,SharedAllocations.zero g combat zero,fun _ => zero,
    fun absent => False.elim (absent priority),?_⟩
  intro opened
  rcases opened with mulligan | bottom
  · exact False.elim (phase.1 mulligan)
  · exact False.elim (phase.2.1 bottom)

 theorem announced (decks : Fin 2 → cards.Deck) (g r : Game) (before : Live decks g)
    (core : SharedTurnCore.Core (playerDecks decks) r) (priorityBefore : InteractionInvariant.HasPriority g)
    (frame : SharedDeclarationControl.Frame g r) (life : ActivatedLifeFrames.Retained g r) : Live decks r := by
  have fields := life.shape
  simp only [ActivatedLifeFrames.shape,Prod.mk.injEq] at fields
  exact priority decks r core (SharedDeclarationControl.flow g r frame life before.flow priorityBefore)
    (SharedDeclarationControl.membership g r frame before.combat)
    (SharedDeclarationControl.zero g r frame (before.zero (Or.inr priorityBefore)))
    (by simpa only [InteractionInvariant.HasPriority,fields.2.1,fields.2.2.1] using priorityBefore)

 theorem geometry (decks : Fin 2 → cards.Deck) (g : Game) (before : Live decks g) : SharedGeometry.Bounded g :=
  SharedCombatGeometry.bound g before.state.resources.1 (by have := before.state.recipe.1; omega) before.combat

#print axioms opening
#print axioms initialized
#print axioms announced
end SharedGlobal
