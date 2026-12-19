import InteractionInventoryResolution

open Aeneas Aeneas.Std mtg_engine

namespace InteractionDraw
open OpeningTransition OpeningActions InteractionInventory

def activeSeat (g : Game) := TwoDeck.atPlayer g.seats (TwoDeck.player g.active)

/-- The draw happens at the upkeep-to-draw boundary. Empty libraries terminate
    without manufacturing a card; a successful draw transfers exactly one. -/
theorem draws (g : Game)
    (hh : (activeSeat g).hand.length ≤ 40) (hl : (activeSeat g).library.length ≤ 40) :
    Game.draw_for_turn g ⦃ r =>
      (r.stack = g.stack) ∧
      (∀ p, (inventory r p).Perm (inventory g p)) ⦄ := by
  unfold Game.draw_for_turn
  rw [player_index_exact]
  simp only [bind_ok]
  have ha := actor_index_bound g.active
  step as ⟨s, back, hs, hback⟩
  have he : s = activeSeat g := by
    cases hp : g.active <;> simpa [activeSeat, TwoDeck.atPlayer, TwoDeck.player, actorIndex, hp] using hs
  by_cases empty : s.library.val = []
  · have zero : s.library.length = 0 := by simpa using congrArg List.length empty
    simp only [pop_card, alloc.vec.Vec.is_empty, zero, Nat.reduceEqDiff, decide_true, ↓reduceIte, bind_ok]
    rw [Foundation.player_other_refines]
    simp only [bind_ok, hback]
    change WP.spec (Result.ok _) _
    rw [WP.spec_ok]
    refine ⟨rfl, ?_⟩
    intro p
    cases hp : g.active <;> cases p <;> simp [inventory, seatCards, he, activeSeat, TwoDeck.atPlayer, TwoDeck.player, actorIndex, hp, Array.set_val_eq]
  · have pos : 0 < s.library.length := by simpa using List.length_pos_iff.mpr empty
    step with Opening.pop_spec s.library pos (by simpa only [he] using hl) as ⟨card, library, c, hc, hlib⟩
    rw [hc]
    have big : 40 < Usize.max := by
      rcases Usize.bounds_eq with h | h <;> simp [h, U32.max, U64.max, U32.numBits, U64.numBits]
    have bound : s.hand.length < Usize.max := by rw [he]; omega
    step as ⟨hand, hhand⟩
    simp only [hback]
    intro p
    have moved : (hand.val ++ library.val).Perm (s.hand.val ++ s.library.val) := by
      rw [hhand, ← hlib]
      simpa only [List.append_assoc] using (List.perm_append_comm : ([c] ++ library.val).Perm (library.val ++ [c])).append_left s.hand.val
    have allcards := moved.append_right (s.graveyard.val ++ s.board.val.map Permanent.card ++ stackCards g.stack.val g.active)
    cases hp : g.active <;> cases p
    all_goals simp [inventory, seatCards, he, activeSeat, TwoDeck.atPlayer, TwoDeck.player, actorIndex, hp, Array.set_val_eq, List.append_assoc] at allcards ⊢
    all_goals exact allcards

@[step] theorem preserves (decks : Player → cards.Deck) (g : Game) (h : Conserved decks g) :
    Game.draw_for_turn g ⦃ r => Conserved decks r ⦄ := by
  have total := seat_total decks g h g.active
  have hh : (activeSeat g).hand.length ≤ 40 := by change (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).hand.length ≤ 40; omega
  have hl : (activeSeat g).library.length ≤ 40 := by change (TwoDeck.atPlayer g.seats (TwoDeck.player g.active)).library.length ≤ 40; omega
  apply WP.spec_mono (draws g hh hl)
  intro r hr p
  exact (hr.2 p).trans (h p)

end InteractionDraw
