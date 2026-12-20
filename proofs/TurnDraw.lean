import TurnPreserve

open Aeneas Aeneas.Std mtg_engine
namespace TurnDraw
open OpeningTransition OpeningActions InteractionDraw

/-- Drawing is its own upkeep boundary, after responses and mana emptying.
    Failure and success retain every unrelated runtime field. -/
def Effect (g r : Game) : Prop :=
  ((activeSeat g).library.val = [] ∧
    r = {g with phase := .Main1, outcome := some {winner := some (Foundation.other g.active), reason := .EmptyLibrary}}) ∨
  ∃ (library hand : alloc.vec.Vec cards.Card) (c : cards.Card),
    library.val ++ [c] = (activeSeat g).library.val ∧
    hand.val = (activeSeat g).hand.val ++ [c] ∧
    r = {g with seats := g.seats.set (actorIndex g.active) {activeSeat g with library,hand}, phase := .Main1}

@[step] theorem draws (g : Game)
    (hh : (activeSeat g).hand.length ≤ 40) (hl : (activeSeat g).library.length ≤ 40) :
    Game.draw_for_turn g ⦃ r => Effect g r ⦄ := by
  unfold Game.draw_for_turn
  rw [player_index_exact]
  simp only [bind_ok]
  have ha := actor_index_bound g.active
  step as ⟨s,back,hs,hback⟩
  have he : s = activeSeat g := by
    cases hp : g.active <;> simpa [activeSeat,TwoDeck.atPlayer,TwoDeck.player,actorIndex,hp] using hs
  by_cases empty : s.library.val = []
  · have zero : s.library.length = 0 := by simpa using congrArg List.length empty
    simp only [pop_card,alloc.vec.Vec.is_empty,zero,Nat.reduceEqDiff,decide_true,↓reduceIte,bind_ok]
    rw [Foundation.player_other_refines]
    simp only [bind_ok,hback,WP.spec_ok]
    change WP.spec (Result.ok _) _
    rw [WP.spec_ok]
    apply Or.inl
    refine ⟨by simpa only [he] using empty,?_⟩
    cases hp : g.active <;> simp [he,activeSeat,TwoDeck.atPlayer,TwoDeck.player,actorIndex,hp]
    all_goals apply Aeneas.Std.Array.ext
    all_goals simp only [Array.set_val_eq]
    all_goals exact List.set_getElem_self _
  · have pos : 0 < s.library.length := by simpa using List.length_pos_iff.mpr empty
    step with Opening.pop_spec s.library pos (by simpa only [he] using hl) as ⟨card,library,c,hc,hlib⟩
    rw [hc]
    have big : 40 < Usize.max := by scalar_tac
    have bound : s.hand.length < Usize.max := by rw [he]; omega
    step as ⟨hand,hhand⟩
    simp only [hback,WP.spec_ok]
    exact Or.inr ⟨library,hand,c,by simpa only [he] using hlib,by simpa only [he] using hhand,by rw [he]⟩

end TurnDraw
