import ActivatedHealthyHistory

open Aeneas Aeneas.Std mtg_engine
namespace ActivatedDiagnosticBounds
open ActivatedGlobal

/-- Unconditional scalar limits required by the runtime diagnostic. -/
structure Valid (g : Game) : Prop where
  turn : g.turn.val ≤ 83
  life : ∀ i : Fin 2, g.seats.val[i.val].life.val ≤ 20 + 400 * g.turn.val

theorem clock (g : Game) (life : AdvancedClock.WindowValid g)
    (positive : 1 ≤ g.turn.val) (turn : g.turn.val ≤ 83) : Valid g := by
  refine ⟨turn,?_⟩
  have ceiling : AdvancedClock.windowCeiling g ≤ 20 + 400 * g.turn.val := by
    have ordinary := AdvancedClock.ceiling_bound g positive
    unfold AdvancedClock.windowCeiling
    split <;> omega
  intro i
  fin_cases i
  · exact Nat.le_trans (life .One) ceiling
  · exact Nat.le_trans (life .Two) ceiling

theorem live (decks : Fin 2 → cards.Deck) (g : Game) (h : Live decks g) (ho : g.outcome = none) : Valid g :=
  clock g (h.state.live.life ho) h.flow.positive
    (Nat.le_of_lt (ActivatedDrawClock.turn_bound g h.state.live.combat.turn.clock ho))

theorem frame (g r : Game) (h : Valid g) (turn : r.turn = g.turn)
    (life : ∀ i : Fin 2, r.seats.val[i.val].life.val ≤ g.seats.val[i.val].life.val) : Valid r := by
  refine ⟨by simpa only [turn] using h.turn,?_⟩
  intro i
  rw [turn]
  exact Nat.le_trans (life i) (h.life i)

theorem resource_frame (g r : Game) (h : Valid g) (effect : ActivatedResourceFrames.Frame g r) : Valid r :=
  frame g r h effect.turn (fun i => by rw [effect.life i])

theorem transition_turn (g r : Game) (effect : InteractionCombatAdvance.Transition g r) : r.turn = g.turn := by
  cases effect with
  | pending => rfl
  | terminal resolved pending effect over => exact (AdvancedClock.effect_frames effect).1
  | normal resolved pruned pending effect alive normal shape retained
  | early resolved pruned pending effect alive normal shape retained =>
    change pruned.turn = g.turn
    rw [shape]
    exact (AdvancedClock.effect_frames effect).1

@[step] theorem advance (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (ho : g.outcome = none) (phase : g.phase = .Damage) (point : g.priority_point = none) :
    Game.advance_damage g ⦃ r => Valid r ⦄ := by
  apply WP.spec_mono (ActivatedAdvanceDamage.advance (playerDecks decks) g h.state ho h.allocations phase point h.flow.snapshot)
  intro r result
  have same := transition_turn g r result.1
  apply clock r result.2
  · simpa only [same] using h.flow.positive
  · simpa only [same] using (live decks g h ho).turn

@[step] theorem resolves (decks : Fin 2 → cards.Deck) (g : Game)
    (h : Live decks g) (ho : g.outcome = none) (rest : alloc.vec.Vec StackSpell) (spell : StackSpell)
    (stack : g.stack.val = rest.val ++ [spell]) :
    Game.resolve_spell (InteractionStack.popped g rest) spell ⦃ r => Valid r ⦄ := by
  apply WP.spec_mono (ActivatedResolutionLife.resolves (playerDecks decks) g h.state.live.combat.turn.state.core
    h.state.live.combat.turn.state.geometry rest spell stack)
  intro r result
  exact frame g r (live decks g h ho) (congrArg Prod.fst result.shape) result.life

#print axioms live
#print axioms advance
#print axioms resolves
end ActivatedDiagnosticBounds
