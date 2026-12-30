import ManaObservation
import ManaColorResources

open Aeneas Aeneas.Std mtg_engine
namespace ManaColorObservation
open ManaColorResources
noncomputable section

theorem append {a b} (same : Equivalent a b) (p : Permanent) : Equivalent (a ++ [p]) (b ++ [p]) := by
  constructor
  · simpa only [total,List.filter_append,List.length_append] using congrArg (· + total [p]) same.1
  · intro color
    rw [count_append,count_append,same.2]

theorem cleared_count (ps : List Permanent) (color : cards.Color) :
    count (ps.map TurnSeats.cleared) color = count ps color := by
  unfold count Mana.matching Mana.available
  simp [List.filter_map,Function.comp_def,TurnSeats.cleared,List.length_map]
  rfl

theorem cleared {a b} (same : Equivalent a b) :
    Equivalent (a.map TurnSeats.cleared) (b.map TurnSeats.cleared) := by
  constructor
  · change ManaGame.ready _ = ManaGame.ready _
    rw [ManaGame.ready_cleared,ManaGame.ready_cleared]
    exact same.1
  · intro color
    rw [cleared_count,cleared_count,same.2]

/-- Untap removes source-identity differences for every color simultaneously. -/
theorem readied {a b} (same : ManaObservation.board a = ManaObservation.board b) :
    Equivalent (a.map TurnSeats.ready) (b.map TurnSeats.ready) := by
  have restore (p : Permanent) : TurnSeats.ready (ManaObservation.permanent p) = TurnSeats.ready p := by
    unfold ManaObservation.permanent
    split <;> rfl
  have actual := congrArg (List.map TurnSeats.ready) same
  simp only [ManaObservation.board,List.map_map,Function.comp_def,restore] at actual
  rw [actual]
  exact ⟨rfl,fun _ => rfl⟩


theorem survivors_count (ps : List Permanent) (dt : Array Bool 240#usize) (color : cards.Color) :
    count (AdvancedDeaths.survivors dt ps) color = count ps color := by
  unfold count AdvancedDeaths.survivors
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro p hp
  unfold Mana.matching Mana.available AdvancedDeaths.dead
  cases land : p.card.val == 0 || p.card.val == 7 || p.card.val == 19 || p.card.val == 37 <;> simp [land]
  tauto

theorem survivors {a b} (same : Equivalent a b) (dt : Array Bool 240#usize) :
    Equivalent (AdvancedDeaths.survivors dt a) (AdvancedDeaths.survivors dt b) := by
  constructor
  · change ManaGame.ready _ = ManaGame.ready _
    rw [ManaGame.ready_survivors,ManaGame.ready_survivors]
    exact same.1
  · intro color
    rw [survivors_count,survivors_count,same.2]

/-- Damage and temporary modifiers leave the physical source attributes intact. -/
theorem shape {a b : List Permanent}
    (same : a.map (fun p => (p.card,p.tapped,p.token.isNone)) = b.map (fun p => (p.card,p.tapped,p.token.isNone))) : Equivalent a b := by
  have transfer (f : cards.Card × Bool × Bool → Bool) :
      (a.filter (fun p => f (p.card,p.tapped,p.token.isNone))).length =
        (b.filter (fun p => f (p.card,p.tapped,p.token.isNone))).length := by
    have eq := congrArg (fun ps => (ps.filter f).length) same
    simpa only [List.filter_map,List.length_map,Function.comp_def] using eq
  constructor
  · exact transfer (fun p => p.2.2 && (p.1.val == 0 || p.1.val == 7 || p.1.val == 19 || p.1.val == 37) && !p.2.1)
  · intro color
    exact transfer (fun p => (p.2.2 && (p.1.val == 0 || p.1.val == 7 || p.1.val == 19 || p.1.val == 37) && !p.2.1) &&
      decide ((Mana.facts p.1).color = color))


/-- Tapping a nonland attacker changes no color's available source count. -/
theorem retapped (ps : List Permanent) (i : Nat) (p : Permanent) (tap : Bool)
    (lookup : ps[i]? = some p) (nonland : ¬TwoDeck.land p.card.val) :
    Equivalent (ps.set i {p with tapped := tap}) ps := by
  have land : (p.card.val == 0 || p.card.val == 7 || p.card.val == 19 || p.card.val == 37) = false := by
    simpa [TwoDeck.land,Bool.or_eq_false_iff,beq_eq_false_iff_ne,not_or,and_assoc] using nonland
  constructor
  · have eq := filter_set ps Mana.available i p {p with tapped := tap} lookup
    simpa [total,Mana.available,land] using eq
  · intro color
    have eq := filter_set ps (Mana.matching color) i p {p with tapped := tap} lookup
    simpa [count,Mana.matching,Mana.available,land] using eq

end
end ManaColorObservation
