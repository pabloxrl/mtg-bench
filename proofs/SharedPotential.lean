import ActivatedPotential
import SharedInventory
import SharedStackEvents
import SharedObjectBounds

open Aeneas Aeneas.Std mtg_engine
namespace SharedPotential
open ActivatedPotential
noncomputable section

/-- Physical cards and paid activations carry spending credit. Captured
triggers have a separate, lifetime-bounded event budget. -/
def paidEntry (s : StackSpell) : Bool := s.ability.isNone || !SharedStackEvents.triggered s

def unspent (s : Seat) : Nat :=
  s.hand.length + s.library.length + (s.board.val.map (fun p => credit p.tapped)).sum

def potential (g : Game) : Nat :=
  (g.stack.val.filter paidEntry).length + unspent g.seats.val[0] + unspent g.seats.val[1] +
    total g.mana.val[0] + total g.mana.val[1]

/-- Each new object may add one untapped-source credit, charged to the
monotone allocator. This permits token sources without assuming forty objects. -/
def Budget (g : Game) : Prop := potential g ≤ 80 + g.next_id.val

theorem stack_partition (stack : List StackSpell) :
    stack.length ≤ (stack.filter paidEntry).length + (stack.filter SharedStackEvents.triggered).length := by
  induction stack with
  | nil => simp
  | cons s rest ih =>
    cases a : s.ability <;> cases t : SharedStackEvents.triggered s <;>
      simp [paidEntry,a,t] at * <;> omega

theorem capacity (g : Game) (paid : Budget g) (events : EventCapacity.Budget g) (tokens : TokenCapacity.Budget g) :
    g.stack.length ≤ 400 ∧ g.stack.length < Usize.max := by
  have split := stack_partition g.stack.val
  have captured := SharedStackEvents.queued g events
  simp only [Budget,potential] at paid
  have allocated : g.next_id.val ≤ 240 := by unfold TokenCapacity.Budget at tokens; omega
  have small : 400 < Usize.max := by scalar_tac
  change g.stack.val.length ≤ 400 ∧ g.stack.val.length < Usize.max
  constructor <;> omega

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
  simp [Budget,potential,unspent,total,InteractionMana.amounts,h.stack,board0,board1,mana0,mana1,one,two,alloc.vec.Vec.length]

/-- Empty-stack phase boundaries may reset all sources. Unique object IDs
bound tokens separately from the conserved physical hand and library cards. -/
theorem reset (decks : Player → cards.Deck) (g : Game)
    (inventory : SharedInventory.Conserved decks g) (fresh : InteractionIdentity.Fresh g)
    (empty : g.stack.val = [])
    (mana : ∀ i : Fin 2, InteractionMana.amounts g.mana.val[i.val] = List.replicate 6 0) : Budget g := by
  have one := SharedInventory.total decks g inventory .One
  have two := SharedInventory.total decks g inventory .Two
  have b0 := source_credits_bound g.seats.val[0].board.val
  have b1 := source_credits_bound g.seats.val[1].board.val
  change (g.seats.val[0].board.val.map (fun p => credit p.tapped)).sum ≤ g.seats.val[0].board.val.length at b0
  change (g.seats.val[1].board.val.map (fun p => credit p.tapped)).sum ≤ g.seats.val[1].board.val.length at b1
  have sub : InteractionIdentity.ids g ⊆ List.range g.next_id.val := by
    intro id member
    exact List.mem_range.mpr (fresh.below id member)
  have bound := fresh.unique.length_le_of_subset sub
  simp only [InteractionIdentity.ids,List.length_append,List.length_map,List.length_range] at bound
  change g.seats.val[0].board.val.length + g.seats.val[1].board.val.length ≤ g.next_id.val at bound
  have mana0 := mana 0
  have mana1 := mana 1
  change InteractionMana.amounts g.mana.val[0] = List.replicate 6 0 at mana0
  change InteractionMana.amounts g.mana.val[1] = List.replicate 6 0 at mana1
  simp [SharedInventory.inventory,SpellDestroy.seatInventory,TwoDeck.atPlayer,TwoDeck.player,
    ActivatedInventory.stackCards,empty] at one two
  simp [Budget,potential,unspent,empty,total,mana0,mana1,alloc.vec.Vec.length]
  omega

#print axioms capacity
#print axioms initialized
#print axioms reset
end
end SharedPotential
