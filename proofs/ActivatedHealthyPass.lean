import ActivatedHealthyBoundary

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedHealthy
open ActivatedGlobal ActivatedWindowFrames

@[step] theorem passes (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (health : Valid g) (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) :
    Game.apply g g.actor .Pass ⦃ r => Valid r.2 ⦄ := by
  have core := h.state.live.combat.turn.state.core
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory (playerDecks decks) g core.structural.inventory core.structural.identities live priority)
  have listed : Action.Pass ∈ actions.val := by simpa only [order] using member
  cases passed : g.priority.passed with
  | false =>
    rw [InteractionPass.waiting g actions live actual listed (core.structural.protocol.owner priority) passed,WP.spec_ok]
    exact health
  | true =>
    by_cases empty : g.stack.val = []
    · apply WP.spec_mono (InteractionPass.advances g actions Valid live actual listed
        (core.structural.protocol.owner priority) passed (by simp [alloc.vec.Vec.length,empty]) ?_)
      · intro r result
        exact result.2
      · intro pool zero
        apply WP.spec_mono (ActivatedBoundaryEffect.advances decks g h live priority empty pool zero)
        intro r result
        apply boundary (ActivatedWindowFrames.cleared g pool) r health ?_ result
        intro i
        fin_cases i
        · exact ActivatedAttack.board_cards (playerDecks decks) g core.structural.inventory .One
        · exact ActivatedAttack.board_cards (playerDecks decks) g core.structural.inventory .Two
    · apply WP.spec_mono (InteractionPass.resolves g actions Valid live actual listed
        (core.structural.protocol.owner priority) passed
        (by simpa [alloc.vec.Vec.length] using List.length_pos_iff.mpr empty) ?_)
      · rintro r ⟨_,resolved,healthy,state⟩
        rw [state]
        exact healthy
      · intro rest spell stack
        exact resolves (playerDecks decks) g core h.state.live.combat.turn.state.geometry health rest spell stack.symm

#print axioms passes
end ActivatedHealthy
