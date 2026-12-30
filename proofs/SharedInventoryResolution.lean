import SharedInventory
import SharedOrdinaryPost
import InteractionInventoryResolution

open Aeneas Aeneas.Std mtg_engine
namespace SharedInventoryResolution
open SharedInventory
open ActivatedInventory (stackCards)
open SpellPost (seated)

theorem ordinary_post (g pruned : Game) (spell : StackSpell)
    (effect : SharedOrdinaryPost.Post g spell pruned) :
    ∀ p, (inventory pruned p).Perm (inventory g p ++ if spell.controller = p then [spell.card] else []) := by
  obtain ⟨grave,added,post⟩ := effect
  let placed : Game := {g with seats := seated g spell grave}
  have cleaned := cleanup placed pruned post
  have moved : ∀ p, (inventory placed p).Perm (inventory g p ++ if spell.controller = p then [spell.card] else []) := by
    intro p
    let seat := TwoDeck.atPlayer g.seats (TwoDeck.player spell.controller)
    have hp := InteractionInventoryResolution.insert_before_tail (seat.hand.val ++ seat.library.val ++ seat.graveyard.val)
      ((seat.board.val.filter (fun p => p.token.isNone)).map Permanent.card ++ stackCards g.stack.val p) spell.card
    cases controller : spell.controller <;> cases p
    all_goals
      simp [inventory,SpellDestroy.seatInventory,placed,seated,seat,controller,added,OpeningTransition.actorIndex,
        TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq,List.append_assoc] at hp ⊢
    all_goals exact hp
  intro p
  exact (cleaned p).trans (moved p)

theorem finish (g : Game) (controller : Player) (failed : Bool) (p : Player) :
    inventory (SpellProgram.finish g controller failed) p = inventory g p := by
  simp only [SpellProgram.finish]
  split_ifs <;> rfl

/-- Captured ability resolution preserves physical inventory while its source
may already be gone and its effect may create or remove tokens. -/
@[step] theorem ability (decks : Player → cards.Deck) (g : Game) (spell : StackSpell)
    (program : spells.Program) (id : U8) (payload : spell.ability = some (id,program))
    (domain : SharedAbilityPost.Composition g spell program) (before : Conserved decks g) :
    Game.resolve_spell g spell ⦃ r => Conserved decks r ⦄ := by
  rw [ActivatedResolution.dispatch g spell id program payload]
  apply WP.spec_mono (SharedAbilityPost.resolves g spell program id payload domain)
  rintro r ⟨after,failed,pruned,effect,post,state⟩ player
  rw [state,finish]
  exact (cleanup after pruned post player).trans
    ((effects g after spell program _ _ failed effect player).trans (before player))

@[step] theorem ordinary (decks : Player → cards.Deck) (g : Game)
    (rest : alloc.vec.Vec StackSpell) (spell : StackSpell) (program : spells.Program)
    (payload : spell.ability = none) (card : spell.card.val < 60)
    (definition : (Mana.facts spell.card).ability = .Spell program)
    (stack : g.stack.val = rest.val ++ [spell]) (before : Conserved decks g)
    (domain : SharedOrdinaryPost.Composition (InteractionStack.popped g rest) spell program) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Conserved decks r ⦄ := by
  rw [SpellProgram.dispatch_expanded _ spell program payload card definition]
  apply WP.spec_mono (SharedOrdinaryPost.resolves _ spell program payload domain)
  rintro r ⟨after,failed,pruned,effect,post,state⟩ player
  rw [state,finish]
  have perm := (ordinary_post after pruned spell post player).trans
    ((effects (InteractionStack.popped g rest) after spell program _ _ failed effect player).append_right _)
  have popped : inventory (InteractionStack.popped g rest) player ++
      (if spell.controller = player then [spell.card] else []) = inventory g player := by
    by_cases same : spell.controller = player <;>
      simp [inventory,stackCards,InteractionStack.popped,stack,List.filter_append,List.map_append,List.append_assoc,same,payload]
  rw [popped] at perm
  exact perm.trans (before player)

#print axioms ability
#print axioms ordinary
end SharedInventoryResolution
