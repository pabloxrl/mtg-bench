import ActivatedPost
import ActivatedInventory
import SpellResolutionInventory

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
    (first second failed : Bool) (physical : SpellPhysical.Physical g)
    (nonalloc : SpellNoAllocation.Program program) (h : SpellProgram.Executed g after spell program first second failed) :
    ∀ player, (inventory after player).Perm (inventory g player) := by
  have conserved := SpellConservation.executed g after spell program first second failed h
  have afterPhysical := SpellPhysical.preserved g after spell program first second failed nonalloc physical h
  apply seats_conserve g after (by have frame := conserved.1; rw [frame])
  have seat : ∀ i : Fin 2, (InteractionInventory.seatCards after.seats.val[i.val]).Perm
      (InteractionInventory.seatCards g.seats.val[i.val]) := by
    intro i
    simpa only [InteractionInventory.seatCards,SpellDestroy.seatInventory,
      SpellPhysical.filter_eq g physical i,SpellPhysical.filter_eq after afterPhysical i] using conserved.2 i
  intro player
  cases player
  · exact seat 0
  · exact seat 1

theorem removed (s r : Seat) (physical : ∀ p ∈ s.board.val, p.token = none) (h : SpellPost.Removed s r) :
    (InteractionInventory.seatCards r).Perm (InteractionInventory.seatCards s) :=
  SpellResolutionInventory.removed s r physical h

theorem post (g pruned : Game) (physical : SpellPhysical.Physical g) (h : ActivatedPost.Post g pruned) :
    ∀ player, (inventory pruned player).Perm (inventory g player) := by
  obtain ⟨s0,s1,h0,h1,frame,_⟩ := h
  rw [frame]
  apply seats_conserve g {ActivatedPost.cleared g s0 s1 with combat := pruned.combat} rfl
  intro player
  cases player
  · simpa [ActivatedPost.cleared,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] using removed _ _ (physical 0) h0
  · simpa [ActivatedPost.cleared,TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] using removed _ _ (physical 1) h1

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
    (physical : SpellPhysical.Physical g) (nonalloc : SpellNoAllocation.Program program)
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
  have effectCards := effects g after spell program _ _ failed physical nonalloc executed
  have cleanupCards := ActivatedConservation.post after pruned
    (SpellPhysical.preserved g after spell program _ _ failed nonalloc physical executed) cleaned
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
