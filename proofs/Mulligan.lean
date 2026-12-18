import CardMoves

open Aeneas Aeneas.Std mtg_engine

namespace Mulligan
/-- Public decisions scan player one before player two. -/
def first (one two : Bool) : Option Usize :=
  if one then some 0#usize else if two then some 1#usize else none

private theorem add_eval (x y : Usize) :
    (x + y : Result Usize) = UScalar.tryMk .Usize (x.val + y.val) := rfl

private theorem add01 : (0#usize + 1#usize : Result Usize) = .ok 1#usize := by
  rcases System.Platform.numBits_eq with h | h <;>
    simp [add_eval, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
      Result.ofOption, h]
private theorem add11 : (1#usize + 1#usize : Result Usize) = .ok 2#usize := by
  rcases System.Platform.numBits_eq with h | h <;>
    simp [add_eval, UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds,
      Result.ofOption, h]

theorem next_unkept_refines (g : Game) :
    Game.next_unkept g = .ok (first (!g.kept.val[0]) (!g.kept.val[1])) := by
  have hb0 : Game.next_unkept_loop.body g 0#usize =
      (if g.kept.val[0] then .ok (.cont 1#usize) else .ok (.done (some 0#usize))) := by
    simp [Game.next_unkept_loop.body, Array.index_usize, add01]
  have hb1 : Game.next_unkept_loop.body g 1#usize =
      (if g.kept.val[1] then .ok (.cont 2#usize) else .ok (.done (some 1#usize))) := by
    simp [Game.next_unkept_loop.body, Array.index_usize, add11]
  have hstop : loop (Game.next_unkept_loop.body g) 2#usize = .ok none := by
    rw [loop]
    simp [Game.next_unkept_loop.body]
  have hsecond : loop (Game.next_unkept_loop.body g) 1#usize =
      .ok (if g.kept.val[1] then none else some 1#usize) := by
    rw [loop, hb1]
    cases h : g.kept.val[1] <;> simp [h, hstop]
  unfold Game.next_unkept Game.next_unkept_loop
  rw [loop, hb0]
  cases h : g.kept.val[0] <;> cases h1 : g.kept.val[1] <;>
    simp [h, h1, hsecond, first]

theorem next_bottom_refines (g : Game) :
    Game.next_bottom g = .ok (first (decide (0 < g.bottom.val[0].val))
      (decide (0 < g.bottom.val[1].val))) := by
  have hb0 : Game.next_bottom_loop.body g 0#usize =
      (if 0 < g.bottom.val[0].val then .ok (.done (some 0#usize)) else .ok (.cont 1#usize)) := by
    simp [Game.next_bottom_loop.body, Array.index_usize, add01]
  have hb1 : Game.next_bottom_loop.body g 1#usize =
      (if 0 < g.bottom.val[1].val then .ok (.done (some 1#usize)) else .ok (.cont 2#usize)) := by
    simp [Game.next_bottom_loop.body, Array.index_usize, add11]
  have hstop : loop (Game.next_bottom_loop.body g) 2#usize = .ok none := by
    rw [loop]
    simp [Game.next_bottom_loop.body]
  have hsecond : loop (Game.next_bottom_loop.body g) 1#usize =
      .ok (if 0 < g.bottom.val[1].val then some 1#usize else none) := by
    rw [loop, hb1]
    by_cases h : 0 < g.bottom.val[1].val <;> simp [h, hstop]
  unfold Game.next_bottom Game.next_bottom_loop
  rw [loop, hb0]
  by_cases h : 0 < g.bottom.val[0].val <;>
    simp [h, hsecond, first]

theorem next_declaration_refines (g : Game) :
    Game.next_declaration g = .ok (first
      (!g.kept.val[0] && g.declarations.val[0].isNone)
      (!g.kept.val[1] && g.declarations.val[1].isNone)) := by
  have hb0 : Game.next_declaration_loop.body g 0#usize =
      (if !g.kept.val[0] && g.declarations.val[0].isNone
        then .ok (.done (some 0#usize)) else .ok (.cont 1#usize)) := by
    cases h : g.kept.val[0] <;> cases hd : g.declarations.val[0] <;>
      simp [Game.next_declaration_loop.body, Array.index_usize, add01,
        core.option.Option.is_none, h, hd]
  have hb1 : Game.next_declaration_loop.body g 1#usize =
      (if !g.kept.val[1] && g.declarations.val[1].isNone
        then .ok (.done (some 1#usize)) else .ok (.cont 2#usize)) := by
    cases h : g.kept.val[1] <;> cases hd : g.declarations.val[1] <;>
      simp [Game.next_declaration_loop.body, Array.index_usize, add11,
        core.option.Option.is_none, h, hd]
  have hstop : loop (Game.next_declaration_loop.body g) 2#usize = .ok none := by
    rw [loop]
    simp [Game.next_declaration_loop.body]
  have hsecond : loop (Game.next_declaration_loop.body g) 1#usize =
      .ok (if !g.kept.val[1] && g.declarations.val[1].isNone then some 1#usize else none) := by
    rw [loop, hb1]
    cases h : (!g.kept.val[1] && g.declarations.val[1].isNone) <;> simp [h, hstop]
  unfold Game.next_declaration Game.next_declaration_loop
  rw [loop, hb0]
  cases h : (!g.kept.val[0] && g.declarations.val[0].isNone) <;>
    simp only [h, Bool.false_eq_true, ↓reduceIte, bind_ok, first, hsecond]

/-- Independent scheduling rule: finish pending bottoms, ask the first unkept
    player, or enter the first upkeep window with active-player priority. -/
def advance (s : TwoDeck.State) : TwoDeck.State :=
  if 0 < s.bottom .one then { s with phase := .bottom, actor := .one }
  else if 0 < s.bottom .two then { s with phase := .bottom, actor := .two }
  else if !s.kept .one then { s with phase := .mulligan, actor := .one }
  else if !s.kept .two then { s with phase := .mulligan, actor := .two }
  else { s with phase := .main1, actor := s.active, priorityPoint := some .upkeep, priorityActive := s.active, priorityHolder := s.active, priorityPassed := false }

theorem advance_refines (g : Game) :
    Game.advance_mulligan g ⦃ g' => TwoDeck.Rel g' (advance (TwoDeck.abstract g)) ⦄ := by
  simp only [Game.advance_mulligan, next_bottom_refines, next_unkept_refines, Game.open_priority, interaction.PriorityWindow.new, bind_ok]
  unfold first
  split_ifs <;> simp_all [TwoDeck.Rel, advance, TwoDeck.abstract,
    TwoDeck.atPlayer, TwoDeck.phase, TwoDeck.player, TwoDeck.priorityPoint]

/-- Returning a hand to its library preserves exact order before shuffling. -/
@[step] theorem return_hand_spec (s : Seat) (hbound : s.library.length + s.hand.length ≤ 40) :
    Game.apply_loop0_loop0 s 0#usize ⦃ r =>
      r.1 = s.life ∧ r.2.1.val = s.library.val ++ s.hand.val ∧
      r.2.2.1 = s.graveyard ∧ r.2.2.2 = s.board ⦄ := by
  unfold Game.apply_loop0_loop0
  apply loop.spec_decr_nat
    (fun x => s.hand.length - x.2.val)
    (fun x => x.1.life = s.life ∧ x.1.hand = s.hand ∧
      x.1.graveyard = s.graveyard ∧ x.1.board = s.board ∧
      x.2.val ≤ s.hand.length ∧
      x.1.library.val = s.library.val ++ s.hand.val.take x.2.val)
  · rintro ⟨seat, k⟩ ⟨hl, hh, hg, hb, hk, hlib⟩
    dsimp only at hl hh hg hb hk hlib
    have hlenlib := congrArg List.length hlib
    simp only [List.length_append, List.length_take] at hlenlib
    unfold Game.apply_loop0_loop0.body
    by_cases hc : k < alloc.vec.Vec.len seat.hand
    · simp only [hc, ↓reduceIte]
      step
      step
      step
      refine ⟨hl, hh, hg, hb, by scalar_tac, ?_, by scalar_tac⟩
      rw [v_post, hlib, k1_post, List.take_succ_eq_append_getElem (by scalar_tac)]
      simp [List.append_assoc, c_post, hh]
    · simp only [hc, ↓reduceIte, WP.spec_ok]
      have heq : k.val = s.hand.length := by scalar_tac
      exact ⟨hl, by simpa [heq] using hlib, hg, hb⟩
  · simp

def advanceGame (g : Game) : Game :=
  if 0 < g.bottom.val[0].val then { g with phase := .Bottom, actor := .One }
  else if 0 < g.bottom.val[1].val then { g with phase := .Bottom, actor := .Two }
  else if !g.kept.val[0] then { g with phase := .Mulligan, actor := .One }
  else if !g.kept.val[1] then { g with phase := .Mulligan, actor := .Two }
  else { g with phase := .Main1, actor := g.active, priority_point := some .Upkeep, priority := ⟨g.active, g.active, false⟩ }

theorem advance_exact (g : Game) : Game.advance_mulligan g = .ok (advanceGame g) := by
  simp only [Game.advance_mulligan, next_bottom_refines, next_unkept_refines, Game.open_priority, interaction.PriorityWindow.new, bind_ok]
  unfold first advanceGame
  split_ifs <;> simp_all

end Mulligan
