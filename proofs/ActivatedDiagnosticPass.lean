import ActivatedDiagnosticDamagePass

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedDiagnosticBounds
open ActivatedGlobal ActivatedWindowFrames

@[step] theorem passes (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (ho : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) :
    Game.apply g g.actor .Pass ⦃ r => Valid r.2 ⦄ := by
  have health := live decks g h ho
  have core := h.state.live.combat.turn.state.core
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory (playerDecks decks) g core.structural.inventory core.structural.identities core.structural.legacy core.structural.triggers_empty ho priority)
  have listed : Action.Pass ∈ actions.val := by simpa only [order] using member
  cases passed : g.priority.passed with
  | false =>
    rw [InteractionPass.waiting g actions ho actual listed (core.structural.protocol.owner priority) passed,WP.spec_ok]
    exact ⟨health.turn,health.life⟩
  | true =>
    by_cases empty : g.stack.val = []
    · by_cases blockers : g.priority_point = some .AfterBlockers
      · have phase : g.phase = .Block := by simpa [InteractionControl.Window,blockers] using h.flow.compatible.window
        apply WP.spec_mono (ActivatedDiagnosticDamagePass.blockers decks g h ho phase blockers member passed empty)
        exact fun _ result => result.2
      by_cases first : g.priority_point = some .AfterFirstDamage
      · have phase : g.phase = .Damage := by
          have compatible := h.flow.compatible.window
          simp [InteractionControl.Window,first] at compatible
          exact compatible.1
        apply WP.spec_mono (ActivatedDiagnosticDamagePass.first_damage decks g h ho phase first member passed empty)
        exact fun _ result => result.2
      apply WP.spec_mono (InteractionPass.advances_actor_stable g actions Valid ho actual listed
        (core.structural.protocol.owner priority) passed (by simp [alloc.vec.Vec.length,empty]) ?_ (fun _ _ valid => ⟨valid.turn,valid.life⟩))
      · intro r result
        exact result.2
      · intro pool zero
        apply WP.spec_mono (ActivatedBoundaryEffect.advances decks g h ho priority empty pool zero)
        intro r result
        exact boundary (ActivatedWindowFrames.cleared g pool) r ⟨health.turn,health.life⟩
          (ActivatedDrawClock.turn_bound g h.state.live.combat.turn.clock ho) blockers first result
    · apply WP.spec_mono (InteractionPass.resolves_actor_stable g actions Valid ho actual listed
        (core.structural.protocol.owner priority) passed
        (by simpa [alloc.vec.Vec.length] using List.length_pos_iff.mpr empty) ?_ (fun _ _ valid => ⟨valid.turn,valid.life⟩))
      · rintro r ⟨_,healthy⟩
        exact ⟨healthy.turn,healthy.life⟩
      · intro rest spell stack
        exact resolves decks g h ho rest spell stack.symm

#print axioms passes
end ActivatedDiagnosticBounds
