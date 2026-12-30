import ActivatedGlobalMenu

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedGlobalPriority
open ActivatedGlobal

@[step] theorem waiting (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (hasPriority : InteractionInvariant.HasPriority g)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) (first : g.priority.passed = false) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  have before := response decks g h (Or.inr hasPriority)
  have core := h.state.live.combat.turn.state.core
  have preserved := WP.spec_and
    (ActivatedResponseDomain.waiting (playerDecks decks) g before live hasPriority member first)
    (ActivatedFlowPriority.waiting (playerDecks decks) g core h.flow hasPriority live member first)
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory (playerDecks decks) g core.structural.inventory core.structural.identities core.structural.legacy core.structural.triggers_empty live hasPriority)
  have exact := InteractionPass.waiting g actions live actual (by simpa only [order] using member)
    (core.structural.protocol.owner hasPriority) first
  rw [exact,WP.spec_ok] at preserved ⊢
  exact ⟨preserved.1.1,fun _ => priority decks _ preserved.1.2 preserved.2.2 hasPriority⟩

@[step] theorem shape (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (hasPriority : InteractionInvariant.HasPriority g)
    (member : Action.Pass ∈ SpellLegalMenu.menu g)
    (passed : g.priority.passed = true) (nonempty : 0 < g.stack.length) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ ActivatedLifeFrames.shape r.2 = ActivatedLifeFrames.shape g ⦄ := by
  have core := h.state.live.combat.turn.state.core
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory (playerDecks decks) g core.structural.inventory core.structural.identities core.structural.legacy core.structural.triggers_empty live hasPriority)
  apply InteractionPass.resolves_actor_stable g actions
    (fun r => ActivatedLifeFrames.shape r = ActivatedLifeFrames.shape g) live actual
    (by simpa only [order] using member) (core.structural.protocol.owner hasPriority) passed nonempty
  · intro rest spell stack
    apply WP.spec_mono (ActivatedResolutionLife.resolves (playerDecks decks) g core
      h.state.live.combat.turn.state.geometry rest spell stack.symm)
    exact fun _ result => result.shape
  · intro r player fields
    exact fields

@[step] theorem passes (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (hasPriority : InteractionInvariant.HasPriority g)
    (member : Action.Pass ∈ SpellLegalMenu.menu g)
    (passed : g.priority.passed = true) (nonempty : 0 < g.stack.length) :
    Game.apply g g.actor .Pass ⦃ r => r.1 = .Ok () ∧ Inv decks r.2 ⦄ := by
  have before := response decks g h (Or.inr hasPriority)
  apply WP.spec_mono (WP.spec_and
    (ActivatedResponseDomain.passes (playerDecks decks) g before live hasPriority member passed nonempty)
    (WP.spec_and
      (ActivatedFlowPriority.passes (playerDecks decks) g h.state.live.combat.turn.state.core
        h.state.live.combat.turn.state.geometry h.flow hasPriority live member passed nonempty)
      (shape decks g h live hasPriority member passed nonempty)))
  intro r result
  have fields := result.2.2.2
  simp only [ActivatedLifeFrames.shape,Prod.mk.injEq] at fields
  refine ⟨result.1.1,fun _ => priority decks r.2 result.1.2 result.2.1.2 ?_⟩
  simpa only [InteractionInvariant.HasPriority,fields.2.1,fields.2.2.1] using hasPriority

#print axioms waiting
#print axioms shape
#print axioms passes
end ActivatedGlobalPriority
