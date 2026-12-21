import InteractionDamageState

namespace SpellResultState
open TwoDeck

def OutcomeValid (s : State) (outcome : Option (Option Player × Loss)) : Prop :=
  match outcome with
  | none => ∀ p, 0 < (s.seats p).life
  | some (some winner,.life) => (s.seats (other winner)).life = 0 ∧ 0 < (s.seats winner).life
  | some (none,.life) => ∀ p, (s.seats p).life = 0
  | some (some winner,.emptyLibrary) => (s.seats (other winner)).library = [] ∧ ∀ p, 0 < (s.seats p).life
  | some (some winner,.concession) => winner = other s.actor ∧ ∀ p, 0 < (s.seats p).life
  | some (none,_) => False

/-- The state invariant permits deck-out by either controller in any priority
    phase. Outcome replacement changes no structural rule or resource bound. -/
theorem outcome_valid {decks s} (h : Valid decks s) (outcome : Option (Option Player × Loss))
    (valid : OutcomeValid s outcome) : Valid decks {s with outcome} := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩
  exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,valid⟩

/-- Spell draws consume library cards without advancing the turn. Whether the
    final draw succeeds or fails, they preserve the initialized turn budget. -/
theorem draws {s r : State} (h : TurnState.DrawBudget s) (live : s.outcome = none)
    (turn : r.turn = s.turn) (point : r.priorityPoint = s.priorityPoint)
    (libraries : ∀ p, (r.seats p).library.length ≤ (s.seats p).library.length) :
    TurnState.DrawBudget r := by
  have one := libraries .one
  have two := libraries .two
  unfold TurnState.DrawBudget at h ⊢
  rw [live] at h
  simp only [turn,point,↓reduceIte] at h ⊢
  split_ifs at h ⊢ <;> omega

end SpellResultState
