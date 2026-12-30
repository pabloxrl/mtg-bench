import OpeningInvariant
import Mana

open Aeneas Aeneas.Std mtg_engine
namespace TokenCapacity
noncomputable section

/-- Allocation credits follow executable programs, not physical-card counts. -/
def instruction : spells.Instruction → Nat
  | .CreateTokens _ _ (.Fixed amount) => amount.val
  | _ => 0

def program (p : spells.Program) : Nat :=
  instruction p.first + (p.second.map instruction).getD 0

/-- One physical allocation plus every token allocation attached to this card.
Unused credits may be discarded, never reused to repeat an event. -/
def card (c : cards.Card) : Nat :=
  1 + match (Mana.facts c).ability with
    | .Spell p => program p
    | .Triggered ability => program ability.program
    | _ => 0

def board (p : Permanent) : Nat :=
  if p.token.isSome then 0 else
    match (Mana.facts p.card).ability with
    | .Triggered ability =>
      match ability.event with
      | .Dies => program ability.program
      | .EntersBattlefield => 0
    | _ => 0

def stack (spell : StackSpell) : Nat :=
  match spell.ability with
  | none => card spell.card
  | some (_,p) => program p

def seat (s : Seat) : Nat :=
  (s.hand.val.map card).sum + (s.library.val.map card).sum + (s.board.val.map board).sum

def remaining (g : Game) : Nat :=
  seat g.seats.val[0] + seat g.seats.val[1] + (g.stack.val.map stack).sum +
    (g.triggers.pending.val.map (fun entry => program entry.program)).sum

def Budget (g : Game) : Prop := g.next_id.val + remaining g ≤ 240

theorem card_bound (c : cards.Card) (hc : c.val < 60) : card c ≤ 3 := by
  have all : ∀ i : Fin 60, ∀ facts : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok facts →
      1 + (match facts.ability with
        | .Spell p => program p
        | .Triggered ability => program ability.program
        | _ => 0) ≤ 3 := by
    intro i facts hf
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
      subst facts <;> simp [program,instruction]
  exact all ⟨c.val,hc⟩ (Mana.facts c) (Mana.expanded_facts_refines c hc)

theorem deck_budget (d : cards.Deck) : (Foundation.deckList d |>.map card).sum ≤ 120 := by
  have supported : ∀ c ∈ Foundation.deckList d, c.val < 60 := by cases d <;> decide +kernel
  have bound : ∀ cs : List cards.Card, (∀ c ∈ cs, c.val < 60) →
      (cs.map card).sum ≤ 3 * cs.length := by
    intro cs
    induction cs with
    | nil => simp
    | cons c cs ih =>
      intro hc
      have head := card_bound c (hc c (by simp))
      have tail := ih (fun c member => hc c (by simp [member]))
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have total := bound (Foundation.deckList d) supported
  simpa [OpeningInvariant.deck_length] using total

theorem seat_opening (d : cards.Deck) (s : Seat) (m b : U8)
    (h : OpeningInvariant.SeatInv d s m b) : seat s ≤ 120 := by
  have perm := (h.cards.map card).sum_eq
  have bound := deck_budget d
  simp only [List.map_append,List.sum_append] at perm
  simp only [seat,h.board,List.map_nil,List.sum_nil,Nat.add_zero]
  omega

/-- Genuine constructor initialization for every shipped forty-card recipe,
including the trigger/token fixtures. Preservation is a separate obligation. -/
@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Budget g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  intro g h
  have one := seat_opening _ _ _ _ (h.seats 0)
  have two := seat_opening _ _ _ _ (h.seats 1)
  simp only [OpeningRound.get] at one two
  simp only [Budget,remaining,h.nextId,h.stack,h.triggers_empty,List.map_nil,List.sum_nil]
  simp at one two
  omega

/-- Popping reserves all allocation credits carried by that stack object. -/
theorem popped (g : Game) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (h : Budget g) (top : g.stack.val = rest.val ++ [spell]) :
    g.next_id.val + stack spell ≤ 240 := by
  simp only [Budget,remaining,top,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton] at h
  omega

#print axioms card_bound
#print axioms initialized
#print axioms popped
end
end TokenCapacity
