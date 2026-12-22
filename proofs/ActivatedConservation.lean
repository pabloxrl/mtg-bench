import ActivatedPost
import ActivatedInventory

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedConservation
open ActivatedInventory

theorem seats_conserve (g after : Game) (stack : after.stack = g.stack)
    (seats : ∀ player, (InteractionInventory.seatCards (TwoDeck.atPlayer after.seats (TwoDeck.player player))).Perm
      (InteractionInventory.seatCards (TwoDeck.atPlayer g.seats (TwoDeck.player player)))) :
    ∀ player, (inventory after player).Perm (inventory g player) := by
  intro player
  simp only [inventory,stack]
  exact (seats player).append_right _

theorem effects (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool) (h : SpellProgram.Executed g after spell program first second failed) :
    ∀ player, (inventory after player).Perm (inventory g player) := by
  have conserved := SpellConservation.executed g after spell program first second failed h
  apply seats_conserve g after (by have frame := conserved.1; rw [frame])
  intro player
  cases player
  · simpa [TwoDeck.atPlayer,TwoDeck.player,InteractionInventory.seatCards,SpellDestroy.seatInventory] using conserved.2 0
  · simpa [TwoDeck.atPlayer,TwoDeck.player,InteractionInventory.seatCards,SpellDestroy.seatInventory] using conserved.2 1

theorem removed (s r : Seat) (h : SpellPost.Removed s r) :
    (InteractionInventory.seatCards r).Perm (InteractionInventory.seatCards s) := by
  simp only [InteractionInventory.seatCards,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2]
  have partition := List.perm_append_comm.trans (SpellStateBased.partition (Array.repeat 80#usize false) s.board.val)
  simpa only [List.append_assoc] using partition.append_left (s.hand.val ++ s.library.val ++ s.graveyard.val)

theorem post (g pruned : Game) (h : ActivatedPost.Post g pruned) :
    ∀ player, (inventory pruned player).Perm (inventory g player) := by
  obtain ⟨s0,s1,h0,h1,frame,_⟩ := h
  rw [frame]
  apply seats_conserve g {ActivatedPost.cleared g s0 s1 with combat := pruned.combat} rfl
  intro player
  cases player
  · simpa [ActivatedPost.cleared,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] using removed _ _ h0
  · simpa [ActivatedPost.cleared,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] using removed _ _ h1

/-- Popping an ability snapshot removes no physical card from either inventory. -/
theorem popped (decks : Player → cards.Deck) (g : Game) (rest : alloc.vec.Vec StackSpell)
    (spell : StackSpell) (source : U8) (program : spells.Program)
    (payload : spell.ability = some (source, program))
    (stack : g.stack.val = rest.val ++ [spell])
    (conserved : ActivatedInventory.Conserved decks g) :
    ActivatedInventory.Conserved decks (InteractionStack.popped g rest) := by
  intro player
  have cards := ActivatedInventory.append_ability rest.val spell source program payload player
  have equal : inventory (InteractionStack.popped g rest) player = inventory g player := by
    simp only [inventory,InteractionStack.popped,stack,cards]
  rw [equal]
  exact conserved player

@[step] theorem resolve_preserves (decks : Player → cards.Deck) (g : Game)
    (inventory : ActivatedInventory.Conserved decks g) (spell : StackSpell) (program : spells.Program)
    (source : U8) (payload : spell.ability = some (source, program))
    (targets : SpellTargets.Ready g)
    (head : SpellInstruction.Ready g spell program.first)
    (next : ∀ middle failedHead,
      SpellInstruction.Effect g spell program.first
        (SpellTargets.slotLegal g program spell.targets .First)
        (SpellTargets.slotLegal g program spell.targets .Second) failedHead middle →
      ∀ instruction, program.second = some instruction → SpellInstruction.Ready middle spell instruction)
    (post : ∀ after failed,
      SpellProgram.Executed g after spell program
        (SpellTargets.slotLegal g program spell.targets .First)
        (SpellTargets.slotLegal g program spell.targets .Second) failed → ActivatedPost.Ready after) :
    spells.Game.resolve_program g spell program ⦃ r => ActivatedInventory.Conserved decks r ⦄ := by
  apply WP.spec_mono (ActivatedPost.resolve g spell program source payload targets head next post)
  intro r hr
  obtain ⟨after,failed,pruned,executed,cleaned,state⟩ := hr
  have effectCards := effects g after spell program _ _ failed executed
  have cleanupCards := ActivatedConservation.post after pruned cleaned
  intro player
  rw [state]
  have terminal : ActivatedInventory.inventory (SpellProgram.finish pruned spell.controller failed) player =
      ActivatedInventory.inventory pruned player := by
    simp only [SpellProgram.finish]
    split <;> rfl
  rw [terminal]
  exact (cleanupCards player).trans ((effectCards player).trans (inventory player))

#print axioms popped
#print axioms resolve_preserves
#print axioms effects
#print axioms post
end ActivatedConservation
