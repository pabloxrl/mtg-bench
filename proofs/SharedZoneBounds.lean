import SharedCore
import SharedObjectBounds

open Aeneas Aeneas.Std mtg_engine
namespace SharedZoneBounds

/-- Only physical zones are bounded by the forty-card inventory. Battlefield
object bounds come separately from the fresh allocation interval. -/
theorem physical (decks : Player → cards.Deck) (g : Game)
    (inventory : SharedInventory.Conserved decks g) (i : Fin 2) :
    g.seats.val[i.val].hand.length + g.seats.val[i.val].library.length +
      g.seats.val[i.val].graveyard.length ≤ 40 := by
  have one := SharedInventory.total decks g inventory .One
  have two := SharedInventory.total decks g inventory .Two
  simp only [SharedInventory.inventory,SpellDestroy.seatInventory,List.length_append,
    TwoDeck.atPlayer,TwoDeck.player] at one two
  have one' : g.seats.val[0].hand.length + g.seats.val[0].library.length +
      g.seats.val[0].graveyard.length ≤ 40 := by
    change g.seats[0].hand.val.length + g.seats[0].library.val.length +
      g.seats[0].graveyard.val.length ≤ 40
    omega
  have two' : g.seats.val[1].hand.length + g.seats.val[1].library.length +
      g.seats.val[1].graveyard.length ≤ 40 := by
    change g.seats[1].hand.val.length + g.seats[1].library.val.length +
      g.seats[1].graveyard.val.length ≤ 40
    omega
  fin_cases i
  · exact one'
  · exact two' 

theorem draw (decks : Player → cards.Deck) (g : Game)
    (inventory : SharedInventory.Conserved decks g) (spell : StackSpell) (amount : U16) :
    SharedInstruction.Ready g spell (.Draw .Controller (.Fixed amount)) := by
  have bound := physical decks g inventory (OpeningTransition.actorFin spell.controller)
  cases hc : spell.controller <;>
    simp [SharedInstruction.Ready,TwoDeck.atPlayer,TwoDeck.player,
      OpeningTransition.actorFin,OpeningTransition.actorIndex,hc] at bound ⊢ <;> omega

#print axioms physical
#print axioms draw
end SharedZoneBounds
