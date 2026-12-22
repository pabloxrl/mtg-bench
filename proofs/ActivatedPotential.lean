import ActivatedAnnouncement
import OpeningInvariant

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedPotential
open InteractionMana

/-- Available mana and untapped sources fund stack growth; cards not yet
    deployed retain one unit of credit for their future permanent or spell. -/
def total (pool : interaction.ManaPool) : Nat :=
  (amounts pool)[0]! + (amounts pool)[1]! + (amounts pool)[2]! +
  (amounts pool)[3]! + (amounts pool)[4]! + (amounts pool)[5]!

def credit (tapped : Bool) : Nat := if tapped then 0 else 1

def unspent (seat : Seat) : Nat :=
  seat.hand.length + seat.library.length + (seat.board.val.map (fun p => credit p.tapped)).sum

def potential (g : Game) : Nat :=
  g.stack.length + unspent g.seats.val[0] + unspent g.seats.val[1] +
    total g.mana.val[0] + total g.mana.val[1]

def Budget (g : Game) : Prop := potential g ≤ 80

theorem capacity (g : Game) (budget : Budget g) : g.stack.length < Usize.max := by
  simp only [Budget,potential] at budget
  have small : 80 < Usize.max := by scalar_tac
  omega

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Budget g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  intro g h
  have one := (h.seats 0).total
  have two := (h.seats 1).total
  have board0 := (h.seats 0).board
  have board1 := (h.seats 1).board
  have mana0 := h.mana .one
  have mana1 := h.mana .two
  change g.seats.val[0].board.val = [] at board0
  change g.seats.val[1].board.val = [] at board1
  change g.seats.val[0].hand.val.length + g.seats.val[0].library.val.length = 40 at one
  change g.seats.val[1].hand.val.length + g.seats.val[1].library.val.length = 40 at two
  change g.mana.val[0].amounts.val = List.replicate 6 0#u16 at mana0
  change g.mana.val[1].amounts.val = List.replicate 6 0#u16 at mana1
  simp [Budget,potential,unspent,total,amounts,credit,h.stack,board0,board1,mana0,mana1,one,two,alloc.vec.Vec.length]

theorem source_credits_bound (board : List Permanent) :
    (board.map (fun p => credit p.tapped)).sum ≤ board.length := by
  induction board with
  | nil => simp
  | cons p rest ih =>
    have bound : credit p.tapped ≤ 1 := by cases ht : p.tapped <;> simp [credit,ht]
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

/-- Empty-stack phase boundaries may reset all tapped sources. Physical
    conservation still bounds their total credit when mana pools are cleared. -/
theorem reset (decks : Player → cards.Deck) (g : Game)
    (inventory : ActivatedInventory.Conserved decks g) (empty : g.stack.val = [])
    (mana : ∀ i : Fin 2, amounts g.mana.val[i.val] = List.replicate 6 0) : Budget g := by
  have one := ActivatedInventory.seat_total decks g inventory .One
  have two := ActivatedInventory.seat_total decks g inventory .Two
  have board0 := source_credits_bound g.seats.val[0].board.val
  have board1 := source_credits_bound g.seats.val[1].board.val
  have mana0 := mana 0
  have mana1 := mana 1
  change amounts g.mana.val[0] = List.replicate 6 0 at mana0
  change amounts g.mana.val[1] = List.replicate 6 0 at mana1
  simp [TwoDeck.atPlayer,TwoDeck.player,ActivatedInventory.stackCards,empty] at one two
  change g.seats.val[0].hand.length + g.seats.val[0].library.length +
    g.seats.val[0].graveyard.length + g.seats.val[0].board.length = 40 at one
  change g.seats.val[1].hand.length + g.seats.val[1].library.length +
    g.seats.val[1].graveyard.length + g.seats.val[1].board.length = 40 at two
  simp [Budget,potential,unspent,empty,total,mana0,mana1,alloc.vec.Vec.length]
  simp only [alloc.vec.Vec.length] at one two
  omega

theorem generic_le_total (cost : registry.ManaCost) (payment : interaction.ManaPool) :
    genericPaid cost payment 6 ≤ total payment := by
  simp only [genericPaid,List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil,
    List.sum_append,List.sum_cons,List.sum_nil,total]
  omega

theorem payment_positive (cost : registry.ManaCost) (pool payment : interaction.ManaPool)
    (payable : Payable cost pool payment) (positive : 0 < cost.generic.val) : 0 < total payment := by
  have bound := generic_le_total cost payment
  rw [payable.1] at bound
  omega

theorem payment_total (pool payment remaining : interaction.ManaPool) (cost : registry.ManaCost)
    (paid : interaction.ManaPool.pay pool cost payment = .ok (some remaining)) :
    total remaining + total payment = total pool := by
  have exact := pay_refines pool payment cost
  rw [paid,WP.spec_ok] at exact
  have h0 := (exact.2 0 (by decide)).2
  have h1 := (exact.2 1 (by decide)).2
  have h2 := (exact.2 2 (by decide)).2
  have h3 := (exact.2 3 (by decide)).2
  have h4 := (exact.2 4 (by decide)).2
  have h5 := (exact.2 5 (by decide)).2
  unfold total
  omega

#print axioms reset
#print axioms source_credits_bound
#print axioms initialized
#print axioms capacity
#print axioms generic_le_total
#print axioms payment_positive
#print axioms payment_total
end ActivatedPotential
