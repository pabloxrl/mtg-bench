import OpeningInvariant
import Mana

open Aeneas Aeneas.Std mtg_engine
namespace CounterCapacity
noncomputable section

/-- Counter credits follow executable programs and captured snapshots. -/
def instruction : spells.Instruction → Nat
  | .AddCounters _ (.Fixed amount) => amount.val
  | _ => 0

def program (p : spells.Program) : Nat :=
  instruction p.first + (p.second.map instruction).getD 0

/-- Pending additions remain reserved until their one-shot program executes. -/
def card (c : cards.Card) : Nat :=
  match (Mana.facts c).ability with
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

def used (g : Game) : Nat :=
  (g.seats.val[0].board.val.map (fun p => p.plus_one_counters.val)).sum +
    (g.seats.val[1].board.val.map (fun p => p.plus_one_counters.val)).sum

def Budget (g : Game) : Prop := used g + remaining g ≤ 320

theorem card_bound (c : cards.Card) (hc : c.val < 60) : card c ≤ 4 := by
  have all : ∀ i : Fin 60, ∀ facts : cards.Facts,
      cards.Card.facts (Usize.ofNat i.val (by scalar_tac)) = .ok facts →
      (match facts.ability with
        | .Spell p => program p
        | .Triggered ability => program ability.program
        | _ => 0) ≤ 4 := by
    intro i facts hf
    fin_cases i <;> simp [cards.Card.facts,cards.CATALOG,Array.index_usize] at hf <;>
      subst facts <;> simp [program,instruction]
  exact all ⟨c.val,hc⟩ (Mana.facts c) (Mana.expanded_facts_refines c hc)

theorem deck_budget (d : cards.Deck) : (Foundation.deckList d |>.map card).sum ≤ 160 := by
  have supported : ∀ c ∈ Foundation.deckList d, c.val < 60 := by cases d <;> decide +kernel
  have bound : ∀ cs : List cards.Card, (∀ c ∈ cs, c.val < 60) →
      (cs.map card).sum ≤ 4 * cs.length := by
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
    (h : OpeningInvariant.SeatInv d s m b) : seat s ≤ 160 := by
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
  have b0 := (h.seats 0).board
  have b1 := (h.seats 1).board
  change g.seats.val[0].board.val = [] at b0
  change g.seats.val[1].board.val = [] at b1
  simp only [Budget,used,remaining,b0,b1,h.stack,h.triggers_empty,List.map_nil,List.sum_nil]
  simp at one two
  omega

/-- Popping reserves every addition carried by that stack object. -/
theorem popped (g : Game) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (h : Budget g) (top : g.stack.val = rest.val ++ [spell]) :
    used g + stack spell ≤ 320 := by
  simp only [Budget,remaining,top,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton] at h
  omega

#print axioms card_bound
#print axioms initialized
#print axioms popped
end
end CounterCapacity
