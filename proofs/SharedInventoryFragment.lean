import SharedInventoryResolution
import SharedTemporaryBounds

open Aeneas Aeneas.Std mtg_engine
namespace SharedInventoryFragment

/-- During ordinary resolution the physical stack card is held outside zones
until cleanup. Captured abilities hold no additional physical source card. -/
def Held := Player → List cards.Card

def Conserved (decks : Player → cards.Deck) (g : Game) (held : Held) : Prop :=
  ∀ player, (SharedInventory.inventory g player ++ held player).Perm (Foundation.deckList (decks player))

def ordinary (spell : StackSpell) : Held := fun player => if spell.controller = player then [spell.card] else []

theorem whole (decks : Player → cards.Deck) (g : Game) (before : SharedInventory.Conserved decks g) :
    Conserved decks g (fun _ => []) := by
  intro player; simpa using before player

theorem popped (decks : Player → cards.Deck) (g : Game) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (payload : spell.ability = none) (top : g.stack.val = rest.val ++ [spell])
    (before : SharedInventory.Conserved decks g) : Conserved decks (InteractionStack.popped g rest) (ordinary spell) := by
  intro player
  have equal : SharedInventory.inventory (InteractionStack.popped g rest) player ++ ordinary spell player =
      SharedInventory.inventory g player := by
    by_cases same : spell.controller = player <;>
      simp [SharedInventory.inventory,ActivatedInventory.stackCards,InteractionStack.popped,top,ordinary,
        List.filter_append,List.map_append,List.append_assoc,same,payload]
  rw [equal]; exact before player

theorem preserved (decks : Player → cards.Deck) (g after : Game) (held : Held)
    (before : Conserved decks g held)
    (effect : ∀ player, (SharedInventory.inventory after player).Perm (SharedInventory.inventory g player)) :
    Conserved decks after held := fun player => ((effect player).append_right _).trans (before player)

theorem instruction (decks : Player → cards.Deck) (g after : Game) (held : Held)
    (spell : StackSpell) (instruction : spells.Instruction) (first second failed : Bool)
    (before : Conserved decks g held)
    (effect : SharedInstruction.Effect g spell instruction first second failed after) : Conserved decks after held := by
  have conserved := SharedConservation.instruction g after spell instruction first second failed effect
  apply preserved decks g after held before
  apply SharedInventory.seats_conserve g after (by rw [conserved.1])
  intro player
  cases player
  · exact conserved.2 0
  · exact conserved.2 1

theorem program (decks : Player → cards.Deck) (g after : Game) (held : Held)
    (spell : StackSpell) (program : spells.Program) (first second failed : Bool)
    (before : Conserved decks g held)
    (effect : SharedProgram.Executed g after spell program first second failed) : Conserved decks after held := by
  exact preserved decks g after held before (SharedInventory.effects g after spell program first second failed effect)

theorem total (decks : Player → cards.Deck) (g : Game) (held : Held)
    (before : Conserved decks g held) (player : Player) :
    (SharedInventory.inventory g player).length + (held player).length = 40 := by
  have same := (before player).length_eq
  simpa only [List.length_append,OpeningInvariant.deck_length] using same

/-- Spell credits held during resolution remain physical inventory. This is
also valid between the two instructions of a program. -/
theorem credits (decks : Player → cards.Deck) (g : Game) (held : Held)
    (before : Conserved decks g held) :
    SpellResource.graveCredit g + SpellResource.credits (held .One) + SpellResource.credits (held .Two) ≤ 18 := by
  have bound (player : Player) : SpellResource.credits (SharedInventory.inventory g player ++ held player) ≤ 9 := by
    have same := ((before player).map SpellResource.credit).sum_eq
    unfold SpellResource.credits
    rw [same]
    exact SpellResource.deck_credit (decks player)
  have one := bound .One
  have two := bound .Two
  simp [SharedInventory.inventory,SpellDestroy.seatInventory,TwoDeck.atPlayer,
    TwoDeck.player,SpellResource.credits] at one two
  simp only [SpellResource.graveCredit,SpellResource.credits]
  omega

#print axioms popped
#print axioms instruction
#print axioms credits
end SharedInventoryFragment
