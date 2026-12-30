import OpeningInvariant
import Mana

open Aeneas Aeneas.Std mtg_engine
namespace EventCapacity
noncomputable section

/-- One capture credit for each registered physical self-trigger card. The
current pool has one ETB or death ability per card and no zone-return effect.
Tokens do not inherit their origin card's trigger. -/
def card (c : cards.Card) : Nat :=
  match (Mana.facts c).ability with
  | .Triggered _ => 1
  | _ => 0

def board (p : Permanent) : Nat :=
  if p.token.isSome then 0 else
    match (Mana.facts p.card).ability with
    | .Triggered ability =>
      match ability.event with
      | .Dies => 1
      | .EntersBattlefield => 0
    | _ => 0

/-- A captured trigger retains its credit on the stack until resolution.
Activated abilities from non-trigger cards contribute no event credit. -/
def stack (s : StackSpell) : Nat := card s.card

def seat (s : Seat) : Nat :=
  (s.hand.val.map card).sum + (s.library.val.map card).sum + (s.board.val.map board).sum

def remaining (g : Game) : Nat :=
  seat g.seats.val[0] + seat g.seats.val[1] + (g.stack.val.map stack).sum + g.triggers.pending.length

def Budget (g : Game) : Prop := remaining g ≤ 80

theorem card_bound (c : cards.Card) : card c ≤ 1 := by
  unfold card
  cases (Mana.facts c).ability <;> simp

theorem list_bound (cs : List cards.Card) : (cs.map card).sum ≤ cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have head := card_bound c
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem seat_opening (d : cards.Deck) (s : Seat) (m b : U8)
    (h : OpeningInvariant.SeatInv d s m b) : seat s ≤ 40 := by
  have perm := (h.cards.map card).sum_eq
  have bound := list_bound (Foundation.deckList d)
  rw [OpeningInvariant.deck_length] at bound
  simp only [List.map_append,List.sum_append] at perm
  simp only [seat,h.board,List.map_nil,List.sum_nil,Nat.add_zero]
  omega

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Budget g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  intro g h
  have one := seat_opening _ _ _ _ (h.seats 0)
  have two := seat_opening _ _ _ _ (h.seats 1)
  simp only [OpeningRound.get] at one two
  simp only [Budget,remaining,h.stack,h.triggers_empty,List.map_nil,List.sum_nil,
    alloc.vec.Vec.length,List.length_nil]
  simp at one two
  omega

theorem pending (g : Game) (budget : Budget g) : g.triggers.pending.length ≤ 80 := by
  unfold Budget remaining at budget
  omega

#print axioms initialized
#print axioms pending
end
end EventCapacity
