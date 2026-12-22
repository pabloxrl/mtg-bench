import ActivatedManaEvents

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedManaEvents
open InteractionMana InteractionResources ManaGame

theorem trace {decks g id payment targets r} (h : ActivatedInvariant.Domain decks g)
    (effect : ActivatedAnnounceEffect.Effect g id payment targets r) (player : Player) :
    ManaAbilityTrace.Expanded (Projection g player) (events g id payment player) (Projection r player) := by
  have boards := counts effect player
  obtain ⟨source,ability,paid,index,stack,member,identity,definition,cost,targets,lookup,result,frame⟩ := effect
  have emitted := selected h member identity definition
  have paymentLaw := ActivatedManaEvents.paid cost
  have actorPool : total (pool r g.actor) 6 =
      total (pool g g.actor) 6 - total (amounts payment) 6 + amount ability.effect := by
    rw [frame]
    cases actor : g.actor <;>
      simpa [pool,TwoDeck.atPlayer,TwoDeck.player,OpeningTransition.actorIndex,
        Array.set_val_eq,InteractionActivation.pool,actor] using paymentLaw.2
  have payable : total (amounts payment) 6 ≤ total (pool g g.actor) 6 := by
    simpa [pool,InteractionActivation.pool] using paymentLaw.1
  have otherPool (different : player ≠ g.actor) : pool r player = pool g player := by
    rw [frame]
    cases actor : g.actor <;> cases player <;>
      simp_all [pool,TwoDeck.atPlayer,TwoDeck.player,OpeningTransition.actorIndex,Array.set_val_eq]
  unfold Projection boardAt
  rw [boards.1,boards.2]
  by_cases actor : player = g.actor
  · subst player
    simp only [events,↓reduceIte,emitted,actorPool]
    exact .spend payable (.produce (.nil _))
  · simp only [events,actor,↓reduceIte,otherPool actor]
    exact .nil _

#print axioms trace
end ActivatedManaEvents
