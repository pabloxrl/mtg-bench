import generated.MtgEngine
open Aeneas Aeneas.Std mtg_engine
namespace CounterInitialization

private theorem bind_success {α β : Type} (m : Result α) (f : α → Result β) (y : β)
    (result : (do let x ← m; f x) = .ok y) :
    ∃ x, m = .ok x ∧ f x = .ok y := by
  cases hm : m using Result.cases <;> simp_all

/-- Frame of a successful actual seat constructor, independent of the shuffled
cards. Constructor totality is a separate existing initialization obligation. -/
theorem seat_empty (deck : cards.Deck) (seed : U64) (output : Seat × U64)
    (returned : Seat.new deck seed = .ok output) : output.1.board.val = [] := by
  unfold Seat.new at returned
  obtain ⟨library, _, returned⟩ := bind_success _ _ _ returned
  obtain ⟨⟨slice, back⟩, _, returned⟩ := bind_success _ _ _ returned
  obtain ⟨⟨shuffled, seed1⟩, _, returned⟩ := bind_success _ _ _ returned
  obtain ⟨⟨hand, rest⟩, _, returned⟩ := bind_success _ _ _ returned
  have equality := Result.ok_injective returned
  cases equality
  rfl

def Zero (g : Game) : Prop :=
  ∀ seat ∈ g.seats.val, ∀ p ∈ seat.board.val, p.plus_one_counters = 0#u16

/-- Every game actually returned by the extracted constructor starts with zero
counters. This does not claim preservation or new-deck constructor totality. -/
theorem new_zero (seed : U64) (decks : Array cards.Deck 2#usize) (g : Game)
    (returned : Game.new seed decks = .ok g) : Zero g := by
  unfold Game.new at returned
  obtain ⟨deck0, _, returned⟩ := bind_success _ _ _ returned
  obtain ⟨⟨seat0, seed0⟩, built0, returned⟩ := bind_success _ _ _ returned
  obtain ⟨deck1, _, returned⟩ := bind_success _ _ _ returned
  obtain ⟨⟨seat1, seed1⟩, built1, returned⟩ := bind_success _ _ _ returned
  have empty0 := seat_empty deck0 seed (seat0, seed0) built0
  have empty1 := seat_empty deck1 seed0 (seat1, seed1) built1
  simp only [interaction.ManaPool.empty, triggers.Batch.new,
    interaction.PriorityWindow.new, bind_ok] at returned
  have equality := Result.ok_injective returned
  cases equality
  simp [Zero, Array.make, empty0, empty1]

#print axioms seat_empty
#print axioms new_zero
end CounterInitialization
