import Deployment

-- Automatic source selection below is the extracted legacy replay adapter.
-- Runtime pool-payment refinement is in InteractionMana; new casting composition remains separate.

open Aeneas Aeneas.Std mtg_engine

namespace ManaChoices
open Mana Deployment

/-- The deck-derived restriction that makes generic payment choices equivalent. -/
def Monocolor (board : List Permanent) (color : cards.Color) : Prop :=
  ∀ p ∈ board, (p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.card.val = 37) → (facts p.card).color = color

theorem matching_mono (board : List Permanent) (color : cards.Color)
    (hm : Monocolor board color) (i : Nat) : matchingAt board color i = availableAt board i := by
  unfold matchingAt availableAt
  cases he : board[i]? with
  | none => rfl
  | some p =>
    have hp : p ∈ board := List.mem_of_getElem? he
    have hc := hm p hp
    simp only [Option.any_some, matching, available]
    by_cases hl : p.card.val = 0 ∨ p.card.val = 7 ∨ p.card.val = 19 ∨ p.card.val = 37
    · simp [hc hl]
    · simp_all

theorem mono_tapped (board : List Permanent) (color : cards.Color) (ids : List Nat)
    (hm : Monocolor board color) : Monocolor (tapped board ids) color := by
  intro p hp hl
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hp
  have hib : i < board.length := by simpa using hi
  have hc := hm board[i] (List.getElem_mem hib)
  rw [tapped_get board ids i hib] at he
  split at he <;> subst p <;> exact hc hl

theorem available_tapped (board : List Permanent) (ids : List Nat) (i : Nat) :
    availableAt (tapped board ids) i = remainingAt board ids i := by
  by_cases hi : i < board.length
  · have hi' : i < (tapped board ids).length := by simpa using hi
    simp only [availableAt, remainingAt, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hi', Option.any_some, tapped_get board ids i hi]
    by_cases hm : i ∈ ids <;> simp [hm, available]
  · simp [availableAt, remainingAt, List.getElem?_eq_none (by simpa using hi), hi]

theorem remaining_resources (board : List Permanent) (ids : List Nat)
    (hn : ids.Nodup) (hs : ∀ i ∈ ids, i < board.length ∧ availableAt board i = true) :
    (scanned (availableAt (tapped board ids)) (tapped board ids).length).length =
      (scanned (availableAt board) board.length).length - ids.length := by
  simp only [tapped_length]
  have he : availableAt (tapped board ids) = remainingAt board ids := funext (available_tapped board ids)
  rw [he]
  exact remaining_count board ids hn hs

/-- Any two explicit distinct eligible payments of equal total leave precisely
    the same affordability for every later creature of this deck's color. -/
theorem explicit_choices_equivalent (board : List Permanent) (color : cards.Color)
    (hm : Monocolor board color) (a b : List Nat)
    (ha : a.Nodup) (hb : b.Nodup) (hlen : a.length = b.length)
    (hsa : ∀ i ∈ a, i < board.length ∧ availableAt board i = true)
    (hsb : ∀ i ∈ b, i < board.length ∧ availableAt board i = true)
    (future : cards.Card) (hc : (facts future).color = color) :
    Payable (tapped board a) future ↔ Payable (tapped board b) future := by
  have hma := mono_tapped board color a hm
  have hmb := mono_tapped board color b hm
  have hca := remaining_resources board a ha hsa
  have hcb := remaining_resources board b hb hsb
  unfold Payable
  have hea : matchingAt (tapped board a) (facts future).color = availableAt (tapped board a) := by
    rw [hc]; exact funext (matching_mono _ _ hma)
  have heb : matchingAt (tapped board b) (facts future).color = availableAt (tapped board b) := by
    rw [hc]; exact funext (matching_mono _ _ hmb)
  simp only [hea, heb]
  rw [hca, hcb, hlen]

def ChoiceEquivalence (g : Game) (c : cards.Card) (color : cards.Color)
    (r : Option (alloc.vec.Vec Usize)) : Prop :=
  ∀ selected, r = some selected → ∀ explicit : List Nat,
      explicit.Nodup → explicit.length = (facts c).colored.val + (facts c).generic.val →
      (∀ i ∈ explicit, i < (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.length ∧
        availableAt (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val i = true) →
      ∀ future : cards.Card, (facts future).color = color →
      (Payable (tapped (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val explicit) future ↔
        Payable (tapped (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val (selected.val.map UScalar.val)) future)

/-- Connect choice equivalence directly to the production selection result. -/
theorem payment_choice_refines (g : Game) (c : cards.Card) (hc : c.val < 52)
    (hb : (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.length ≤ 40)
    (hcards : ∀ p ∈ (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val, p.card.val < 52)
    (color : cards.Color)
    (hm : Monocolor (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).board.val color) :
    Game.legacy_payment g c ⦃ r => ChoiceEquivalence g c color r ⦄ := by
  apply WP.spec_mono (payment_checked g c hc hb hcards)
  rintro r ⟨_, _, hs⟩ selected he explicit hn hl hel future hf
  have hsel := hs selected he
  apply explicit_choices_equivalent _ color hm explicit (selected.val.map UScalar.val)
    hn hsel.1 (by simpa using hl.trans hsel.2.1.symm) hel
  · intro j hj
    obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hj
    exact hsel.2.2.1 idx hidx
  · exact hf

end ManaChoices
