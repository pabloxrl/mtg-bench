import SharedConservation
import SharedCleanup
import ActivatedInventory

open Aeneas Aeneas.Std mtg_engine
namespace SharedInventory
open SpellDestroy (seatInventory)
open ActivatedInventory (stackCards)

/-- Tokens occupy object slots but never physical-card inventory. Ability
snapshots similarly occupy the stack without adding another source card. -/
def inventory (g : Game) (player : Player) : List cards.Card :=
  seatInventory (TwoDeck.atPlayer g.seats (TwoDeck.player player)) ++ stackCards g.stack.val player

def Conserved (decks : Player → cards.Deck) (g : Game) : Prop :=
  ∀ player, (inventory g player).Perm (Foundation.deckList (decks player))

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Conserved (fun p => OpeningRound.get decks (OpeningTransition.actorFin p)) g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  intro g h player
  have hs := h.seats (OpeningTransition.actorFin player)
  have seat_eq : TwoDeck.atPlayer g.seats (TwoDeck.player player) =
      OpeningRound.get g.seats (OpeningTransition.actorFin player) := by cases player <;> rfl
  unfold inventory
  rw [seat_eq]
  simp only [seatInventory,hs.graveyard,hs.board,h.stack,stackCards,List.filter_nil,List.map_nil,List.append_nil]
  exact hs.cards

theorem supported (decks : Player → cards.Deck) (g : Game) (h : Conserved decks g)
    (player : Player) (card : cards.Card) (member : card ∈ inventory g player) : card.val < 60 := by
  have registered : ∀ c ∈ Foundation.deckList (decks player), c.val < 60 := by cases decks player <;> decide +kernel
  exact registered card ((h player).mem_iff.mp member)

theorem total (decks : Player → cards.Deck) (g : Game) (h : Conserved decks g) (player : Player) :
    (inventory g player).length = 40 := by
  rw [(h player).length_eq]
  exact OpeningInvariant.deck_length _

theorem seats_conserve (g after : Game) (stack : after.stack = g.stack)
    (seats : ∀ player, (seatInventory (TwoDeck.atPlayer after.seats (TwoDeck.player player))).Perm
      (seatInventory (TwoDeck.atPlayer g.seats (TwoDeck.player player)))) :
    ∀ player, (inventory after player).Perm (inventory g player) := by
  intro player
  simp only [inventory,stack]
  exact (seats player).append_right _

theorem effects (g after : Game) (spell : StackSpell) (program : spells.Program)
    (first second failed : Bool)
    (effect : SharedProgram.Executed g after spell program first second failed) :
    ∀ player, (inventory after player).Perm (inventory g player) := by
  have conserved := SharedConservation.executed g after spell program first second failed effect
  apply seats_conserve g after (by rw [conserved.1])
  intro player
  cases player
  · exact conserved.2 0
  · exact conserved.2 1

theorem removed (s r : Seat) (dt : Array Bool 240#usize)
    (effect : TriggerDeathRemoval.SeatEffect s r dt) : (seatInventory r).Perm (seatInventory s) := by
  simp only [seatInventory,effect.2.1,effect.2.2.1,effect.2.2.2.1,effect.2.2.2.2]
  have partition := List.perm_append_comm.trans (AdvancedDeaths.partition dt s.board.val)
  simpa only [List.append_assoc] using partition.append_left (s.hand.val ++ s.library.val ++ s.graveyard.val)

theorem cleanup (g pruned : Game) (effect : SharedCleanup.Post g pruned) :
    ∀ player, (inventory pruned player).Perm (inventory g player) := by
  obtain ⟨cleared,removed,frame,_⟩ := effect
  obtain ⟨batch,s0,s1,pending,h0,h1,state⟩ := removed
  rw [frame,state]
  refine seats_conserve g _ ?_ ?_
  · rfl
  intro player
  cases player
  · simpa [TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] using SharedInventory.removed _ _ _ h0
  · simpa [TwoDeck.atPlayer,TwoDeck.player,Array.set_val_eq] using SharedInventory.removed _ _ _ h1

#print axioms initialized
#print axioms effects
#print axioms cleanup
end SharedInventory
