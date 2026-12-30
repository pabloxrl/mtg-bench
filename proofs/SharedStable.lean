import SharedRecipeReadiness

open Aeneas Aeneas.Std mtg_engine
namespace SharedStable
noncomputable section

/-- The state-based lethal predicate classifies lands as physical objects;
a token's provenance card cannot make that token a land. -/
def land (p : Permanent) : Bool := p.token.isNone &&
  (p.card.val == 0 || p.card.val == 7 || p.card.val == 19 || p.card.val == 37)

def Stable (g : Game) : Prop := ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val,
  land p = true ∨ p.damage.val < (PermanentToughness.effective p).toNat

def LandsZero (g : Game) : Prop := ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val,
  land p = true → p.damage.val = 0

theorem survivor (dt : Array Bool 240#usize) (ps : List Permanent)
    (p : Permanent) (member : p ∈ AdvancedDeaths.survivors dt ps) :
    land p = true ∨ p.damage.val < (PermanentToughness.effective p).toNat := by
  obtain ⟨_,alive⟩ := List.mem_filter.mp member
  simp only [Bool.not_eq_true'] at alive
  change (!land p && (decide ((PermanentToughness.effective p).toNat ≤ p.damage.val) || dt.val[p.id.val]!)) = false at alive
  simp only [Bool.and_eq_false_iff,Bool.not_eq_false',Bool.or_eq_false_iff,
    decide_eq_false_iff_not,not_le] at alive
  exact alive.elim Or.inl (fun h => Or.inr h.1)

theorem removed (g after : Game) (dt : Array Bool 240#usize)
    (effect : TriggerDeathRemoval.Effect g after dt) : Stable after := by
  obtain ⟨batch,s0,s1,pending,h0,h1,state⟩ := effect
  rw [state]
  intro i p member
  fin_cases i
  · simp only [Array.set_val_eq] at member
    have board : p ∈ s0.board.val := by simpa [Array.set_val_eq] using member
    rw [h0.2.2.2.2] at board
    exact survivor dt _ p board
  · simp only [Array.set_val_eq] at member
    have board : p ∈ s1.board.val := by simpa [Array.set_val_eq] using member
    rw [h1.2.2.2.2] at board
    exact survivor dt _ p board

@[step] theorem initialized (seed : U64) (decks : Array cards.Deck 2#usize) :
    Game.new seed decks ⦃ g => Stable g ∧ LandsZero g ⦄ := by
  apply WP.spec_mono (OpeningInvariant.initialized seed decks)
  intro g h
  constructor <;> intro i p member
  all_goals
    have empty : g.seats.val[i.val].board.val = [] := (h.seats i).board
    rw [empty] at member
    contradiction

theorem marks (decks : Player → cards.Deck) (g : Game)
    (core : SharedRecipeCore.Core decks g) (stable : Stable g) (lands : LandsZero g) :
    ∀ i : Fin 2, ∀ p ∈ g.seats.val[i.val].board.val, p.damage.val ≤ 647 := by
  intro i p hp
  rcases stable i p hp with isLand | alive
  · rw [lands i p hp isLand]; decide
  · have temporary := SharedTemporaryBounds.bounded decks g core.inventory core.temporary i p hp
    have counters := SharedObjectBounds.counter_bound g core.resources.2.2 i p hp
    have bounds := SharedCharacteristicBounds.toughness p (core.board i p hp) counters
      ⟨temporary.2.2.1,by have upper := temporary.2.2.2; omega⟩
    omega

@[step] theorem removes (decks : Player → cards.Deck) (g : Game)
    (core : SharedRecipeCore.Core decks g) (dt : Array Bool 240#usize) :
    triggers.Game.remove_lethal_with_triggers g dt ⦃ r => Stable r ⦄ := by
  have ready := SharedRecipeReadiness.deaths decks g core
  apply WP.spec_mono (TriggerDeathRemoval.removes g dt ready.room ready.boards ready.graves
    ready.cards ready.identities ready.toughness)
  exact fun r effect => removed g r dt effect

#print axioms initialized
#print axioms removed
#print axioms marks
#print axioms removes
end
end SharedStable
