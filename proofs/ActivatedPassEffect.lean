import ActivatedTriggerFrames

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedPassEffect
open ActivatedGlobal ActivatedWindowFrames

def Resolved (g r : Game) : Prop :=
  ∃ (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (resolved : Game),
    rest.val ++ [spell] = g.stack.val ∧
    ActivatedResolveEffect.Effect (InteractionStack.popped g rest) spell resolved ∧
    r = {resolved with actor := resolved.active}

def Boundary (g r : Game) : Prop :=
  ∃ pool, InteractionMana.amounts pool = List.replicate 6 0 ∧
    ActivatedBoundaryEffect.Effect (cleared g pool) r

def Effect (g r : Game) : Prop :=
  if g.priority.passed then
    if g.stack.val = [] then Boundary g r else Resolved g r
  else r = {g with actor := InteractionPriority.other g.actor, priority := {g.priority with holder := InteractionPriority.other g.actor,passed := true}}

@[step] theorem passes (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (live : g.outcome = none) (priority : InteractionInvariant.HasPriority g)
    (member : Action.Pass ∈ SpellLegalMenu.menu g) :
    Game.apply g g.actor .Pass ⦃ r => Effect g r.2 ⦄ := by
  have core := h.state.live.combat.turn.state.core
  obtain ⟨actions,actual,_,order⟩ := InteractionEffects.exact_result _ _
    (SpellLegalMenu.from_physical_inventory (playerDecks decks) g core.structural.inventory core.structural.identities core.structural.legacy core.structural.triggers_empty live priority)
  have listed : Action.Pass ∈ actions.val := by simpa only [order] using member
  cases passed : g.priority.passed with
  | false =>
    rw [InteractionPass.waiting g actions live actual listed (core.structural.protocol.owner priority) passed,WP.spec_ok]
    simp [Effect,passed]
  | true =>
    by_cases empty : g.stack.val = []
    · apply WP.spec_mono (InteractionPass.advances g actions (Boundary g) live actual listed
        (core.structural.protocol.owner priority) passed (by simp [alloc.vec.Vec.length,empty]) ?_ ?_)
      · intro r result
        simpa [Effect,passed,empty] using result.2
      · intro pool zero
        apply WP.spec_mono (ActivatedBoundaryEffect.advances decks g h live priority empty pool zero)
        exact fun r result => ⟨pool,zero,result⟩
      · rintro r ⟨pool,zero,effect⟩
        rw [ActivatedTriggerFrames.boundary _ r effect]
        exact core.structural.triggers_empty
    · let Q := fun resolved => ∃ (rest : alloc.vec.Vec StackSpell) (spell : StackSpell),
        rest.val ++ [spell] = g.stack.val ∧ ActivatedResolveEffect.Effect (InteractionStack.popped g rest) spell resolved
      apply WP.spec_mono (InteractionPass.resolves g actions Q live actual listed
        (core.structural.protocol.owner priority) passed
        (by simpa [alloc.vec.Vec.length] using List.length_pos_iff.mpr empty) ?_ ?_)
      · rintro r ⟨_,resolved,⟨rest,spell,stack,effect⟩,state⟩
        simp only [Effect,passed,empty,↓reduceIte]
        exact ⟨rest,spell,resolved,stack,effect,state⟩
      · intro rest spell stack
        apply WP.spec_mono (ActivatedResolveEffect.resolves (playerDecks decks) g core
          h.state.live.combat.turn.state.geometry rest spell stack.symm)
        exact fun r result => ⟨rest,spell,stack,result⟩
      · rintro r ⟨rest,spell,stack,effect⟩
        have frame := ActivatedTriggerFrames.effect _ r spell effect
        change r.triggers = _ at frame
        rw [frame]
        exact core.structural.triggers_empty

#print axioms passes
end ActivatedPassEffect
